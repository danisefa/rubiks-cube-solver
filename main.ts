// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from scratch.
// Phase 1 drives the cube into the subgroup G1 (all pieces oriented, slice edges in
// place); phase 2 solves inside G1. Both phases are IDA* over coordinate pruning
// tables built at startup. Search is cut off by a fixed node budget, never by the
// clock, so two runs write identical bytes. The solver also tries the inverse cube:
// a short solution of the inverse, inverted, is a short solution of the cube.
// Node 22 runs this file as main.ts. Plain JavaScript, no dependencies.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------------------
// Cube model: cubie form. Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7),
// edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11). A move number is
// face*3 + power, face order U R F D L B, power 0 quarter, 1 half, 2 counter.
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
const MOVE_NAME = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// The six face turns as cubie permutations and orientation deltas. For a move
// cube q applied to a cube c: cp'[to] = c.cp[q.cp[to]],
// co'[to] = (c.co[q.cp[to]] + q.co[to]) % 3, and likewise for the edges mod 2.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet positions (Kociemba order: U R F D L B, nine facelets each, row by
// row as seen from outside). Corners and edges as [facelet indices].
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into cubie form, or null when it names no cube.
function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2,
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// Apply one face turn (face 0..5, power 0..2 meaning 1..3 quarter turns) to a
// cubie cube in place, using the move tables above.
function turnCube(c, face, power) {
  const qcp = BASIC_CP[face];
  const qco = BASIC_CO[face];
  const qep = BASIC_EP[face];
  const qeo = BASIC_EO[face];
  for (let k = 0; k <= power; k++) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let to = 0; to < 8; to++) {
      const from = qcp[to];
      ncp[to] = c.cp[from];
      nco[to] = (c.co[from] + qco[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      const from = qep[to];
      nep[to] = c.ep[from];
      neo[to] = (c.eo[from] + qeo[to]) % 2;
    }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
  return c;
}

function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

// The inverse cube: invert the permutations and negate the orientations.
function invertCube(c) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[c.cp[i]] = i;
    co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[c.ep[i]] = i;
    eo[c.ep[i]] = c.eo[i];
  }
  return { cp, co, ep, eo };
}

// Invert a move sequence: reverse it, quarter turns swap direction, halves stay.
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = (m % 3 === 1) ? m : m + (m % 3 === 0 ? 2 : -2);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Coordinates. twist 0..2186 (corner orientation, base 3 over co[0..6]),
// flip 0..2047 (edge orientation, base 2 over eo[0..10]), slice 0..494
// (which 4 of 12 edge slots hold the UD-slice edges FR FL BL BR, counted so
// the solved cube is 0), corn 0..40319 (corner permutation), edge 0..40319
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

// Factorial index of a permutation of 0..n-1.
function permIndex(a) {
  const n = a.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}

// Permutation of 0..n-1 from its factorial index.
function permFromIndex(idx, n) {
  const a = new Array(n);
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    a[i] = pool.splice(q, 1)[0];
    idx -= q * f;
  }
  return a;
}

// All 495 choices of 4 slots out of 12, in lexicographic order, and a
// 12-bit-mask -> rank lookup for the slice coordinate.
const SLICE_COMBOS = [];
const SLICE_RANK = new Int16Array(4096).fill(-1);
for (let a = 0; a < 9; a++)
  for (let b = a + 1; b < 10; b++)
    for (let c = b + 1; c < 11; c++)
      for (let d = c + 1; d < 12; d++) {
        const mask = (1 << a) | (1 << b) | (1 << c) | (1 << d);
        SLICE_RANK[mask] = SLICE_COMBOS.length;
        SLICE_COMBOS.push([a, b, c, d]);
      }

function twistIndex(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function twistCo(t) {
  const co = new Array(8);
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    co[i] = t % 3;
    sum += co[i];
    t = (t / 3) | 0;
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipIndex(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function flipEo(f) {
  const eo = new Array(12);
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    eo[i] = f % 2;
    sum += eo[i];
    f = (f / 2) | 0;
  }
  eo[11] = sum % 2;
  return eo;
}

// Slice coordinate of an edge permutation: 0..494, the rank of the set of
// slots holding the UD-slice edges (FR FL BL BR), counted so the solved cube
// (slice edges in slots 8..11) is 0. The order of the slice edges is not
// part of this coordinate: it is the phase-2 slice permutation below.
function sliceIndex(ep) {
  let mask = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) mask |= 1 << i;
  return 494 - SLICE_RANK[mask];
}

// Corner permutation coordinate, edge (U/D) permutation coordinate, and the
// slice-edge order coordinate.
function cornIndex(cp) { return permIndex(cp); }
function edgeIndex(ep) { return permIndex(ep.slice(0, 8)); }
function slicepIndex(ep) {
  const order = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) order.push(ep[i] - 8);
  return permIndex(order);
}

// Apply a face turn to a corner-orientation array / edge-orientation array /
// permutation array, returning a fresh array.
function applyCo(co, face, power) {
  let cur = co;
  for (let k = 0; k <= power; k++) {
    const qcp = BASIC_CP[face];
    const qco = BASIC_CO[face];
    const nxt = new Array(8);
    for (let to = 0; to < 8; to++) nxt[to] = (cur[qcp[to]] + qco[to]) % 3;
    cur = nxt;
  }
  return cur;
}
function applyEo(eo, face, power) {
  let cur = eo;
  for (let k = 0; k <= power; k++) {
    const qep = BASIC_EP[face];
    const qeo = BASIC_EO[face];
    const nxt = new Array(12);
    for (let to = 0; to < 12; to++) nxt[to] = (cur[qep[to]] + qeo[to]) % 2;
    cur = nxt;
  }
  return cur;
}
function applyPerm(p, face, power, n) {
  let cur = p;
  for (let k = 0; k <= power; k++) {
    const qp = n === 8 ? BASIC_CP[face] : BASIC_EP[face];
    const nxt = new Array(n);
    for (let to = 0; to < n; to++) nxt[to] = cur[qp[to]];
    cur = nxt;
  }
  return cur;
}

// Move tables, built once at startup. twistMove[m*2187+t], flipMove[m*2048+f],
// sliceMove[m*495+s] cover all 18 moves; cornMove, edgeMove and slicepMove
// cover only the 10 phase-2 moves (U/D quarters, R/L/F/B halves), indexed
// by phase-2 move number j.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const P2_FACE = P2_MOVES.map((m) => (m / 3) | 0);
let TW_MOVE;
let FL_MOVE;
let SL_MOVE;
let CP_MOVE;
let EP_MOVE;
let SP_MOVE;

function buildMoveTables() {
  TW_MOVE = new Int32Array(18 * 2187);
  for (let t = 0; t < 2187; t++) {
    const co = twistCo(t);
    for (let m = 0; m < 18; m++) {
      TW_MOVE[m * 2187 + t] = twistIndex(applyCo(co, (m / 3) | 0, m % 3));
    }
  }
  FL_MOVE = new Int32Array(18 * 2048);
  for (let f = 0; f < 2048; f++) {
    const eo = flipEo(f);
    for (let m = 0; m < 18; m++) {
      FL_MOVE[m * 2048 + f] = flipIndex(applyEo(eo, (m / 3) | 0, m % 3));
    }
  }
  SL_MOVE = new Int32Array(18 * 495);
  for (let s = 0; s < 495; s++) {
    const slots = SLICE_COMBOS[494 - s];
    const ep = new Array(12);
    let u = 0;
    for (let i = 0; i < 12; i++) ep[i] = -1;
    for (let k = 0; k < 4; k++) ep[slots[k]] = 8 + k;
    for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = u++;
    for (let m = 0; m < 18; m++) {
      const ep2 = applyPerm(ep, (m / 3) | 0, m % 3, 12);
      SL_MOVE[m * 495 + s] = sliceIndex(ep2);
    }
  }
  CP_MOVE = new Int32Array(10 * 40320);
  for (let c = 0; c < 40320; c++) {
    const cp = permFromIndex(c, 8);
    for (let j = 0; j < 10; j++) {
      CP_MOVE[j * 40320 + c] = permIndex(applyPerm(cp, P2_FACE[j], P2_MOVES[j] % 3, 8));
    }
  }
  EP_MOVE = new Int32Array(10 * 40320);
  for (let e = 0; e < 40320; e++) {
    const ep8 = permFromIndex(e, 8);
    const ep = ep8.concat([8, 9, 10, 11]);
    for (let j = 0; j < 10; j++) {
      const ep2 = applyPerm(ep, P2_FACE[j], P2_MOVES[j] % 3, 12);
      EP_MOVE[j * 40320 + e] = permIndex(ep2.slice(0, 8));
    }
  }
  SP_MOVE = new Int32Array(10 * 24);
  for (let s = 0; s < 24; s++) {
    const order = permFromIndex(s, 4);
    const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8 + order[0], 8 + order[1], 8 + order[2], 8 + order[3]];
    for (let j = 0; j < 10; j++) {
      const ep2 = applyPerm(ep, P2_FACE[j], P2_MOVES[j] % 3, 12);
      SP_MOVE[j * 24 + s] = slicepIndex(ep2);
    }
  }
}

// Pruning tables: BFS depths from solved, Int8Array, -1 unvisited.
function bfsPrune(size, moveCount, moveFn) {
  const prun = new Int8Array(size).fill(-1);
  prun[0] = 0;
  let depth = 0;
  let frontier = [0];
  while (frontier.length > 0) {
    depth++;
    const next = [];
    for (const s of frontier) {
      for (let m = 0; m < moveCount; m++) {
        const ns = moveFn(m, s);
        if (prun[ns] === -1) {
          prun[ns] = depth;
          next.push(ns);
        }
      }
    }
    frontier = next;
  }
  return prun;
}

let TW_PRUN;
let FL_PRUN;
let SL_PRUN;
let CP_PRUN;
let EP_PRUN;
let SP_PRUN;
// Combined phase-1 pruning tables: (corner orientation, slice) and (edge
// orientation, slice). Each bounds the phase-1 distance far more tightly
// than its parts, which is what keeps the phase-1 search from wandering
// through the first, unpruned levels of the tree.
let TS_PRUN;
let FS_PRUN;
// Combined phase-2 pruning tables: (corner permutation, slice order) and
// (U/D edge permutation, slice order). Each bounds the phase-2 distance at
// least as tightly as its parts do, and usually much more tightly, which is
// what keeps the phase-2 search from re-proving shallow depths.
let CS_PRUN;
let ES_PRUN;

function buildPruneTables() {
  TW_PRUN = bfsPrune(2187, 18, (m, s) => TW_MOVE[m * 2187 + s]);
  FL_PRUN = bfsPrune(2048, 18, (m, s) => FL_MOVE[m * 2048 + s]);
  SL_PRUN = bfsPrune(495, 18, (m, s) => SL_MOVE[m * 495 + s]);
  TS_PRUN = bfsPrune(2187 * 495, 18, (m, s) => {
    const t = (s / 495) | 0;
    return TW_MOVE[m * 2187 + t] * 495 + SL_MOVE[m * 495 + (s % 495)];
  });
  FS_PRUN = bfsPrune(2048 * 495, 18, (m, s) => {
    const f = (s / 495) | 0;
    return FL_MOVE[m * 2048 + f] * 495 + SL_MOVE[m * 495 + (s % 495)];
  });
  CP_PRUN = bfsPrune(40320, 10, (j, s) => CP_MOVE[j * 40320 + s]);
  EP_PRUN = bfsPrune(40320, 10, (j, s) => EP_MOVE[j * 40320 + s]);
  SP_PRUN = bfsPrune(24, 10, (j, s) => SP_MOVE[j * 24 + s]);
  // Combined tables: state = perm * 24 + slice, moved with the part tables.
  CS_PRUN = bfsPrune(40320 * 24, 10, (j, s) => {
    const c = (s / 24) | 0;
    return CP_MOVE[j * 40320 + c] * 24 + SP_MOVE[j * 24 + (s % 24)];
  });
  ES_PRUN = bfsPrune(40320 * 24, 10, (j, s) => {
    const e = (s / 24) | 0;
    return EP_MOVE[j * 40320 + e] * 24 + SP_MOVE[j * 24 + (s % 24)];
  });
}

// ---------------------------------------------------------------------------
// Search. Both phases are IDA* over the pruning tables. A shared node budget
// (never the clock) cuts the search off, so repeated runs agree byte for byte.
// ---------------------------------------------------------------------------
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U R F D L B
const NODE_BUDGET = 120000000; // nodes per cube, split evenly over cube/inverse
const PER_CALL_CAP = 300000; // nodes one phase-2 attempt may spend
const FIRST_CALL_CAP = 1000000; // ... more for the first attempt (the fallback)
const MAX_PHASE1 = 12;
const MAX_PHASE2 = 18;
const ENUM_PER_DEPTH = 2000; // phase-1 solutions collected at each depth
const ENUM_NODE_CAP = 20000000; // nodes one depth's enumeration may spend
const TRIES_PER_DEPTH = 1000; // candidates phase-2 is tried on, per depth
const P2_NODE_CAP_PER_DEPTH = 15000000; // phase-2 nodes spent per depth

const budget = { used: 0, limit: 0, callLimit: Infinity, over: false, aborted: false };
function tick() {
  budget.used++;
  if (budget.used > budget.limit) budget.over = true;
  else if (budget.used > budget.callLimit) budget.aborted = true;
}

// Phase 1: enumerate the sequences of exactly depthLeft moves that end in G1
// (twist, flip and slice all zero), calling onSolution with each. Returns
// false when enumeration should stop (budget gone, or the callback said so).
function phase1Exact(tw, fl, sl, depthLeft, prevFace, path, onSolution) {
  if (budget.over) return false;
  tick();
  if (tw === 0 && fl === 0 && sl === 0) {
    if (depthLeft === 0) return onSolution(path);
    // Do NOT abandon the branch here: a sequence that passes through G1 and
    // comes back lands in a different G1 state, and that state may have a
    // much shorter phase-2 distance than the one the shorter prefix reaches.
    // (Abandoning it would throw away exactly the short totals this search
    // is for.) Fall through and keep descending.
  }
  const h = Math.max(TS_PRUN[tw * 495 + sl], FS_PRUN[fl * 495 + sl]);
  if (h > depthLeft) return true;
  if (depthLeft === 0) return true;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === OPP[prevFace] && face < prevFace) continue;
    path.push(m);
    const ok = phase1Exact(
      TW_MOVE[m * 2187 + tw], FL_MOVE[m * 2048 + fl], SL_MOVE[m * 495 + sl],
      depthLeft - 1, face, path, onSolution,
    );
    path.pop();
    if (!ok || budget.over) return false;
  }
  return true;
}

// Phase 2: IDA* inside G1, exact depth, first solution wins. Returns
// 'found' (foundPath set), 'abort' (a node cap was hit) or 'none'.
let foundPath = null;
function phase2DFS(cp, ep, sp, depthLeft, prevJ, path) {
  if (budget.over || budget.aborted) return 'abort';
  tick();
  if (cp === 0 && ep === 0 && sp === 0) {
    foundPath = path.slice();
    return 'found';
  }
  const h = Math.max(CS_PRUN[cp * 24 + sp], ES_PRUN[ep * 24 + sp]);
  if (h > depthLeft) return 'none';
  if (depthLeft === 0) return 'none';
  const prevFace = prevJ < 0 ? -1 : P2_FACE[prevJ];
  for (let j = 0; j < 10; j++) {
    const face = P2_FACE[j];
    if (face === prevFace) continue;
    // Opposite faces commute, so keep one order only. (Half turns on R/L/F/B
    // do NOT all commute with each other -- R2 and F2 share pieces -- so no
    // ordering is imposed on them beyond the opposite-face rule.)
    if (prevFace >= 0 && face === OPP[prevFace] && face < prevFace) continue;
    path.push(P2_MOVES[j]);
    const r = phase2DFS(
      CP_MOVE[j * 40320 + cp], EP_MOVE[j * 40320 + ep], SP_MOVE[j * 24 + sp],
      depthLeft - 1, j, path,
    );
    path.pop();
    if (r !== 'none') return r;
  }
  return 'none';
}

// Shortest phase-2 solution from a G1 state, up to maxD moves, or null.
function phase2Solve(cp, ep, sp, maxD) {
  const lb = Math.max(CS_PRUN[cp * 24 + sp], ES_PRUN[ep * 24 + sp]);
  for (let d = lb; d <= maxD; d++) {
    foundPath = null;
    const r = phase2DFS(cp, ep, sp, d, -1, []);
    if (r === 'found') return foundPath;
    if (r === 'abort') return null;
  }
  return null;
}

// Solve one cube with a node budget. Returns the move list, or null.
// For each phase-1 depth, all the phase-1 solutions are collected, ranked by
// their optimistic total (depth + phase-2 lower bound), and phase 2 is run on
// the most promising ones first: a short total needs a G1 state whose
// phase-2 distance is small, and the lower bound says which states those are.
function solveOne(cube, nodeLimit) {
  budget.used = 0;
  budget.limit = nodeLimit;
  budget.callLimit = Infinity;
  budget.over = false;
  budget.aborted = false;
  const start = {
    tw: twistIndex(cube.co),
    fl: flipIndex(cube.eo),
    sl: sliceIndex(cube.ep),
  };
  let best = null;
  let bestLen = 99;
  let firstTried = false;
  const lb1 = Math.max(TS_PRUN[start.tw * 495 + start.sl], FS_PRUN[start.fl * 495 + start.sl]);
  const candidates = [];
  for (let d1 = lb1; d1 <= MAX_PHASE1 && !budget.over; d1++) {
    if (d1 >= bestLen) break;
    let count = 0;
    const enumStart = budget.used;
    phase1Exact(start.tw, start.fl, start.sl, d1, -1, [], (path) => {
      if (budget.over) return false;
      if (++count > ENUM_PER_DEPTH) return false;
      if (budget.used - enumStart > ENUM_NODE_CAP) return false;
      const c2 = cloneCube(cube);
      for (const m of path) turnCube(c2, (m / 3) | 0, m % 3);
      const cp = cornIndex(c2.cp);
      const ep = edgeIndex(c2.ep);
      const sp = slicepIndex(c2.ep);
      const lb = Math.max(CS_PRUN[cp * 24 + sp], ES_PRUN[ep * 24 + sp]);
      candidates.push({ path: path.slice(), d1, lb, cp, ep, sp });
      return true;
    });
    candidates.sort((a, b) => (a.d1 + a.lb) - (b.d1 + b.lb) || a.lb - b.lb);
    let tried = 0;
    const p2Start = budget.used;
    for (const cand of candidates) {
      if (budget.over) break;
      if (tried >= TRIES_PER_DEPTH) break;
      if (budget.used - p2Start > P2_NODE_CAP_PER_DEPTH) break;
      if (cand.d1 + cand.lb >= bestLen) continue;
      const maxD2 = Math.min(bestLen - cand.d1 - 1, MAX_PHASE2);
      if (maxD2 < cand.lb) continue;
      cand.tried = true;
      tried++;
      budget.callLimit = budget.used + (firstTried ? PER_CALL_CAP : FIRST_CALL_CAP);
      budget.aborted = false;
      // Take the shortest phase-2 solution for the state: the iterative
      // deepening search proves each depth below the true one, and those
      // proofs are cheap now that the combined tables prune hard, while a
      // single depth-first pass would return a solution near the limit and
      // throw away the moves the shorter one saves.
      const s2 = phase2Solve(cand.cp, cand.ep, cand.sp, maxD2);
      budget.callLimit = Infinity;
      budget.aborted = false;
      firstTried = true;
      if (s2 !== null && cand.d1 + s2.length < bestLen) {
        best = cand.path.concat(s2);
        bestLen = best.length;
      }
    }
    for (let i = candidates.length - 1; i >= 0; i--) {
      if (candidates[i].tried) candidates.splice(i, 1);
    }
  }
  return best;
}

// Solve a cube, trying it and its inverse under the node budget and keeping
// the shorter answer. A solution of the inverse, inverted, solves the cube.
function solveCube(cube) {
  const half = (NODE_BUDGET / 2) | 0;
  const fwd = solveOne(cube, half);
  const inv = solveOne(invertCube(cube), NODE_BUDGET - half);
  let best = fwd;
  if (inv !== null) {
    const cand = invertMoves(inv);
    if (best === null || cand.length < best.length) best = cand;
  }
  return best ?? [];
}

// ---------------------------------------------------------------------------
// Entry point: read every cube under the input directory, solve it, write its
// move string under the output directory.
// ---------------------------------------------------------------------------
function main() {
  buildMoveTables();
  buildPruneTables();
  for (const id of readdirSync(INPUT_DIR).sort()) {
    const text = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
    const cube = cubeFromFacelets(text);
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveCube(cube);
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
  }
}

main();
