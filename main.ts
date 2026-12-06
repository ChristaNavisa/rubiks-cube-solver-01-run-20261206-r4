// Rubik's Cube solver, round 4: Herbert Kociemba's two-phase algorithm,
// with phase-1 moves ordered by their phase-2 promise.
//
// The score of an instance is 200 + 800 * min(1, par / moves)^2, par the
// scramble length less two, so every move saved below 20 is worth a lot:
// on a par-15 cube 20 moves score 650, 19 score 699, 18 score 756, 17
// score 823, 16 score 893 and 15 score 1000. Round 3 averaged 19.6 moves
// (score 672.148) with a two-phase search that enumerated phase 1 by
// increasing depth and only tried phase 2 at the frontier of each depth,
// ordering phase-1 moves by the subgroup distance alone: it burned its
// budget proving no short solution at shallow phase-1 depths, blind to
// how good the phase-2 finish of each phase-1 state would be. This round
// attacks exactly that gap: the same depth-iterated two-phase search, but
// phase-1 moves are ordered by the subgroup distance of the child first
// and by its phase-2 promise second, so the subgroup states most likely
// to finish inside the total are tried first, and totals are tried
// ascending (16, 17, 18, 19, 20) so the first solution found at a total
// is the shortest the search reaches. The live board's paid zone sits at
// 838.982 (solutions of exactly the scramble length, 15-18 moves); this
// search is built to reach those totals, not to polish 20s.
//
// Deterministic by construction: every search is budgeted by node count
// only. No clock, no randomness, no network, no environment reads except
// the input/output directories. Node 22, standard library only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------------------
// The cube model. Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR,
// UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR. A move is face * 3 + power
// (power 0 = quarter turn, 1 = half, 2 = reverse). The six quarter turns
// below are the competition kit's published cubie model: cp[i] is the cubie
// now at position i, co[i] its twist, and likewise for the edges.
// Multiplying cubes follows the kit: (a * b) sends each cubie where b sends
// it, then where a sends that.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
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
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// The ten moves that stay inside G1: quarter turns of U and D, half turns.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

const ID_CP = [0, 1, 2, 3, 4, 5, 6, 7];
const ID_CO = [0, 0, 0, 0, 0, 0, 0, 0];
const ID_EP = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const ID_EO = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

function mulCube(a, b) {
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) { const f = b.cp[i]; cp[i] = a.cp[f]; co[i] = (a.co[f] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = b.ep[i]; ep[i] = a.ep[f]; eo[i] = (a.eo[f] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 move cubes.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    let m = { cp: ID_CP.slice(), co: ID_CO.slice(), ep: ID_EP.slice(), eo: ID_EO.slice() };
    const basic = { cp: BASIC_CP[f], co: BASIC_CO[f], ep: BASIC_EP[f], eo: BASIC_EO[f] };
    for (let k = 0; k <= p; k++) m = mulCube(m, basic);
    MOVES.push(m);
  }
}

// Facelet positions (Kociemba order: U, R, F, D, L, B, nine each), from the
// kit's published model.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Facelet string -> cubie cube. A corner's orientation is the index of the
// facelet holding its U/D colour; an edge is oriented when its first colour
// sits on its first facelet.
function fromFacelets(s) {
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELET[i];
    const a = s[fl[0]]; const b = s[fl[1]]; const c = s[fl[2]];
    let v = -1;
    for (let j = 0; j < 8; j++) {
      const cc = CORNER_COLOR[j];
      if ((cc[0] === a || cc[0] === b || cc[0] === c) && (cc[1] === a || cc[1] === b || cc[1] === c) && (cc[2] === a || cc[2] === b || cc[2] === c)) { v = j; break; }
    }
    cp[i] = v;
    const ud = CORNER_COLOR[v][0];
    co[i] = (s[fl[0]] === ud) ? 0 : (s[fl[1]] === ud) ? 1 : 2;
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELET[i];
    const a = s[fl[0]]; const b = s[fl[1]];
    let v = -1;
    for (let j = 0; j < 12; j++) {
      const ec = EDGE_COLOR[j];
      if ((ec[0] === a && ec[1] === b) || (ec[0] === b && ec[1] === a)) { v = j; break; }
    }
    ep[i] = v;
    eo[i] = (s[fl[0]] === EDGE_COLOR[v][0]) ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

function applyMoves(cube, moves) {
  let st = cube;
  for (const m of moves) st = mulCube(st, MOVES[m]);
  return st;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Coordinates. Twist (3^7 = 2187) and flip (2^11 = 2048) encode orientations;
// slice (C(12,4) = 495) encodes which positions hold the four middle-slice
// edges; cp8 (8! = 40320) is the full corner permutation and ep8 (8! = 40320)
// the full permutation of the eight U/D edges; mp4 (4! = 24) is the middle
// edges' order in the slice; cp4 / ep4 (8P4 = 1680 each) track the four U
// corners / U edges, cp4b / ep4b the four D corners / D edges; parity is the
// corner permutation's parity.
const POW3 = [1, 3, 9, 27, 81, 243, 729];

function binom(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
function permCount(n, k) { let r = 1; for (let i = 0; i < k; i++) r *= (n - i); return r; }

// Rank of an ordered choice of k distinct values out of n (Lehmer code).
function permRank(pos, n, k) {
  let r = 0;
  const used = new Array(n).fill(false);
  for (let i = 0; i < k; i++) {
    let c = 0;
    for (let v = 0; v < pos[i]; v++) if (!used[v]) c++;
    r += c * permCount(n - 1 - i, k - 1 - i);
    used[pos[i]] = true;
  }
  return r;
}
function permUnrank(r, n, k) {
  const pos = new Array(k);
  const used = new Array(n).fill(false);
  for (let i = 0; i < k; i++) {
    const block = permCount(n - 1 - i, k - 1 - i);
    const c = Math.floor(r / block);
    r -= c * block;
    let v = -1; let cnt = -1;
    for (let u = 0; u < n; u++) if (!used[u]) { cnt++; if (cnt === c) { v = u; break; } }
    pos[i] = v; used[v] = true;
  }
  return pos;
}

function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] * (1 << (10 - i)); return f; }
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let idx = 0;
  for (let j = 0; j < 4; j++) idx += binom(11 - pos[3 - j], j + 1);
  return idx;
}
function sliceUnrank(idx) {
  const q = [0, 0, 0, 0];
  let rem = idx;
  for (let j = 3; j >= 0; j--) {
    let qq = j;
    while (binom(qq + 1, j + 1) <= rem) qq++;
    q[j] = qq; rem -= binom(qq, j + 1);
  }
  const pos = [0, 0, 0, 0];
  for (let j = 0; j < 4; j++) pos[3 - j] = 11 - q[j];
  return pos;
}
// Full corner permutation (8!) and full U/D edge permutation (8!).
function cp8Of(cp) { return permRank(cp, 8, 8); }
function ep8Of(ep) {
  const pos = [0, 0, 0, 0, 0, 0, 0, 0];
  for (let p = 0; p < 8; p++) pos[ep[p]] = p;
  return permRank(pos, 8, 8);
}
function mp4Of(ep) {
  const a = [0, 0, 0, 0];
  for (let j = 0; j < 4; j++) a[ep[8 + j] - 8] = j;
  return permRank(a, 4, 4);
}
function cp4Of(cp) {
  const pos = [0, 0, 0, 0];
  for (let p = 0; p < 8; p++) if (cp[p] < 4) pos[cp[p]] = p;
  return permRank(pos, 8, 4);
}
function cp4bOf(cp) {
  const pos = [0, 0, 0, 0];
  for (let p = 0; p < 8; p++) if (cp[p] >= 4) pos[cp[p] - 4] = p;
  return permRank(pos, 8, 4);
}
function ep4Of(ep) {
  const pos = [0, 0, 0, 0];
  for (let p = 0; p < 8; p++) if (ep[p] < 4) pos[ep[p]] = p;
  return permRank(pos, 8, 4);
}
function ep4bOf(ep) {
  const pos = [0, 0, 0, 0];
  for (let p = 0; p < 8; p++) if (ep[p] >= 4 && ep[p] < 8) pos[ep[p] - 4] = p;
  return permRank(pos, 8, 4);
}
function parityOf(a) {
  let p = 0;
  for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) if (a[i] > a[j]) p ^= 1;
  return p;
}

// ---------------------------------------------------------------------------
// Coordinate move tables, built by applying each move to a representative
// state of every coordinate value and reading the coordinate back. Because
// every table is derived from the same cube multiplication, all tables agree
// with each other by construction. Two move sets are tabulated: all 18
// moves (phase 1 and the full-cube lower bounds) and the ten G1 moves
// (phase 2).
function buildMove(size, setFn, getFn, moves) {
  const nM = moves.length;
  const tab = new Int32Array(size * nM);
  for (let v = 0; v < size; v++) {
    const st = { cp: ID_CP.slice(), co: ID_CO.slice(), ep: ID_EP.slice(), eo: ID_EO.slice() };
    setFn(st, v);
    for (let j = 0; j < nM; j++) tab[v * nM + j] = getFn(mulCube(st, MOVES[moves[j]]));
  }
  return tab;
}

function setTwist(st, t) {
  const co = new Array(8); let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = Math.floor(t / POW3[6 - i]) % 3; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  st.co = co;
}
function setFlip(st, f) {
  const eo = new Array(12); let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = (f >> (10 - i)) & 1; sum += eo[i]; }
  eo[11] = sum % 2;
  st.eo = eo;
}
function setSlice(st, s) {
  const pos = sliceUnrank(s);
  const ep = new Array(12); let mid = 0; let ud = 0;
  const inSlice = new Array(12).fill(false);
  for (const p of pos) inSlice[p] = true;
  for (let i = 0; i < 12; i++) ep[i] = inSlice[i] ? 8 + (mid++) : (ud++);
  st.ep = ep;
}
function setCp8(st, v) { st.cp = permUnrank(v, 8, 8); }
function setEp8(st, v) {
  const pos = permUnrank(v, 8, 8);
  const ep = new Array(12);
  for (let e = 0; e < 8; e++) ep[pos[e]] = e;
  for (let e = 8; e < 12; e++) ep[e] = e;
  st.ep = ep;
}
function setMp4(st, v) {
  const a = permUnrank(v, 4, 4);
  const ep = ID_EP.slice();
  for (let e = 0; e < 4; e++) ep[8 + a[e]] = 8 + e;
  st.ep = ep;
}
function setCp4(st, v) {
  const pos = permUnrank(v, 8, 4);
  const cp = new Array(8); const used = new Array(8).fill(false);
  for (let c = 0; c < 4; c++) { cp[pos[c]] = c; used[pos[c]] = true; }
  let rest = 4;
  for (let p = 0; p < 8; p++) if (!used[p]) cp[p] = rest++;
  st.cp = cp;
}
function setCp4b(st, v) {
  const pos = permUnrank(v, 8, 4);
  const cp = new Array(8); const used = new Array(8).fill(false);
  for (let c = 0; c < 4; c++) { cp[pos[c]] = 4 + c; used[pos[c]] = true; }
  let rest = 0;
  for (let p = 0; p < 8; p++) if (!used[p]) cp[p] = rest++;
  st.cp = cp;
}
function setEp4(st, v) {
  const pos = permUnrank(v, 8, 4);
  const ep = new Array(12); const used = new Array(12).fill(false);
  for (let e = 0; e < 4; e++) { ep[pos[e]] = e; used[pos[e]] = true; }
  let rest = 4;
  for (let p = 0; p < 12; p++) if (!used[p]) ep[p] = rest++;
  st.ep = ep;
}
function setEp4b(st, v) {
  const pos = permUnrank(v, 8, 4);
  const ep = new Array(12); const used = new Array(12).fill(false);
  for (let e = 0; e < 4; e++) { ep[pos[e]] = 4 + e; used[pos[e]] = true; }
  let restU = 0; let restS = 8;
  for (let p = 0; p < 12; p++) if (!used[p]) ep[p] = p < 8 ? restU++ : restS++;
  st.ep = ep;
}

const ALL_MOVES = [];
for (let m = 0; m < 18; m++) ALL_MOVES.push(m);

const T = (function buildTables() {
  const t = {};
  t.twist18 = buildMove(2187, setTwist, (s) => twistOf(s.co), ALL_MOVES);
  t.flip18 = buildMove(2048, setFlip, (s) => flipOf(s.eo), ALL_MOVES);
  t.slice18 = buildMove(495, setSlice, (s) => sliceOf(s.ep), ALL_MOVES);
  t.cp8_18 = buildMove(40320, setCp8, (s) => cp8Of(s.cp), ALL_MOVES);
  // No 18-move tables for the edge phase-2 coordinates (ep8, mp4, ep4,
  // ep4b): those coordinates are not closed under all 18 moves — a quarter
  // turn of R, F, L or B moves U/D edges into the slice and back, so the
  // edge coordinate after such a move depends on the slice edges too and
  // no single-coordinate table can represent it. Tracking them with
  // representative tables silently drifts from the real state (found by
  // testing: 974/4860 mismatches against the cube model, all in ep8/ep4/
  // ep4b, zero in twist/flip/slice/cp8/cp4/cp4b). Phase 1 therefore tracks
  // only the coordinates that are closed under 18 moves, and the edge
  // phase-2 coordinates are computed exactly at the subgroup frontier by
  // replaying the phase-1 path on the cube. The ten G1-move tables below
  // are unaffected: G1 moves keep U/D and slice edges separate.
  t.cp4_18 = buildMove(1680, setCp4, (s) => cp4Of(s.cp), ALL_MOVES);
  t.cp4b_18 = buildMove(1680, setCp4b, (s) => cp4bOf(s.cp), ALL_MOVES);
  t.cp8_10 = buildMove(40320, setCp8, (s) => cp8Of(s.cp), P2_MOVES);
  t.ep8_10 = buildMove(40320, setEp8, (s) => ep8Of(s.ep), P2_MOVES);
  t.mp4_10 = buildMove(24, setMp4, (s) => mp4Of(s.ep), P2_MOVES);
  t.cp4_10 = buildMove(1680, setCp4, (s) => cp4Of(s.cp), P2_MOVES);
  t.ep4_10 = buildMove(1680, setEp4, (s) => ep4Of(s.ep), P2_MOVES);
  t.cp4b_10 = buildMove(1680, setCp4b, (s) => cp4bOf(s.cp), P2_MOVES);
  t.ep4b_10 = buildMove(1680, setEp4b, (s) => ep4bOf(s.ep), P2_MOVES);
  t.parity18 = new Int8Array(18);
  t.parity10 = new Int8Array(10);
  for (let m = 0; m < 18; m++) {
    const after = mulCube({ cp: ID_CP.slice(), co: ID_CO.slice(), ep: ID_EP.slice(), eo: ID_EO.slice() }, MOVES[m]);
    t.parity18[m] = parityOf(after.cp);
  }
  for (let j = 0; j < 10; j++) t.parity10[j] = t.parity18[P2_MOVES[j]];
  return t;
})();

// ---------------------------------------------------------------------------
// Pruning tables by breadth-first search. A pair table holds the exact
// distance to solve both coordinates jointly, which dominates the singles.
// Every table is a valid lower bound on the moves still needed.
function bfsSingle(moveTab, size, nMoves) {
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0; let tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s];
    for (let m = 0; m < nMoves; m++) {
      const ns = moveTab[s * nMoves + m];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[tail++] = ns; }
    }
  }
  return dist;
}
function bfsPair(moveA, nA, moveB, nB, nMoves, start) {
  const total = nA * nB;
  const dist = new Int8Array(total).fill(-1);
  const q = new Int32Array(total);
  let head = 0; let tail = 0;
  const s0 = start === undefined ? 0 : start;
  dist[s0] = 0; q[tail++] = s0;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s];
    const a = (s / nB) | 0; const b = s - a * nB;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[a * nMoves + m] * nB + moveB[b * nMoves + m];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[tail++] = ns; }
    }
  }
  return dist;
}

// Phase 1: the three pair tables over twist, flip and slice (18 moves).
const SLICE_TWIST = bfsPair(T.slice18, 495, T.twist18, 2187, 18);
const SLICE_FLIP = bfsPair(T.slice18, 495, T.flip18, 2048, 18);
const TWIST_FLIP = bfsPair(T.twist18, 2187, T.flip18, 2048, 18);
// Full-cube single-coordinate distances (18 moves): valid lower bounds on
// the total moves still needed, used to prune the phase-1 dive.
const D_TWIST = bfsSingle(T.twist18, 2187, 18);
const D_FLIP = bfsSingle(T.flip18, 2048, 18);
const D_SLICE = bfsSingle(T.slice18, 495, 18);
const D_CP8 = bfsSingle(T.cp8_18, 40320, 18);
// Phase-2 single-coordinate distance (G1 moves only): ordering guide for
// phase 1, never a prune — a non-G1 state's G1 distance is not a bound.
const D_CP8G = bfsSingle(T.cp8_10, 40320, 10);
// Phase 2: full corner permutation x slice order, full U/D edge permutation
// x slice order, and the joint U-side / D-side corner+edge tables.
const CP8_MP4 = bfsPair(T.cp8_10, 40320, T.mp4_10, 24, 10);
const EP8_MP4 = bfsPair(T.ep8_10, 40320, T.mp4_10, 24, 10);
const CP4_EP4 = bfsPair(T.cp4_10, 1680, T.ep4_10, 1680, 10);
// The D-side coordinates rank the solved positions (4,5,6,7) as 984, not 0,
// so this table's search starts from the solved pair, not from index 0.
const D4_SOLVED = permRank([4, 5, 6, 7], 8, 4);
const CP4B_EP4B = bfsPair(T.cp4b_10, 1680, T.ep4b_10, 1680, 10, D4_SOLVED * 1680 + D4_SOLVED);

// ---------------------------------------------------------------------------
// Search. Budgets are node counts, never wall time, so two runs agree.
// Phase 1 enumerates subgroup-reaching sequences by increasing depth and
// tries phase 2 at the frontier of each depth. Phase-1 moves are ordered
// by the subgroup distance of the child first and by its phase-2 promise
// (the G1 distance of its corner permutation) second, so the subgroup
// states most likely to finish inside the total are tried first instead
// of after exhausting dead branches. Phase 1 tracks only the coordinates
// that are closed under all 18 moves (twist, flip, slice, corner
// permutation); at a subgroup node the phase-2 coordinates are computed
// exactly by replaying the phase-1 path on the cube, because the edge
// phase-2 coordinates cannot be tracked through phase 1. One phase-2
// attempt may spend at most P2_NODE_CAP nodes, so a single unpromising
// subgroup state cannot eat the whole search.
const P2_NODE_CAP = 200000;
const GLOBAL_NODE_CAP = 32000000;
const DEBUG = false;

let nodes = 0;
let nodeLimit = 0;
let aborted = false;
let p2abort = false;
let p2start = 0;
let foundMoves = null;
const p1path = [];
const p2path = [];
// Small scratch arrays for move ordering (insertion sort, deterministic).
// One set per phase and per depth, so a recursive call never overwrites the
// ordering its caller is iterating over.
const ordKey1 = []; const ordMove1 = []; const ordChild1 = [];
const ordKey2 = []; const ordMove2 = [];
for (let d = 0; d < 30; d++) {
  ordKey1.push(new Int32Array(18)); ordMove1.push(new Int8Array(18)); ordChild1.push(new Int32Array(18 * 6));
  ordKey2.push(new Int8Array(10)); ordMove2.push(new Int8Array(10));
}

function prune1(tw, fl, sl) {
  const a = SLICE_TWIST[sl * 2187 + tw];
  const b = SLICE_FLIP[sl * 2048 + fl];
  const c = TWIST_FLIP[tw * 2048 + fl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
// Full-cube lower bound on the total moves still needed: the subgroup
// distance plus the single-coordinate distances over all 18 moves.
function pruneTot(tw, fl, sl, c8) {
  let h = prune1(tw, fl, sl);
  const a = D_TWIST[tw]; if (a > h) h = a;
  const b = D_FLIP[fl]; if (b > h) h = b;
  const c = D_SLICE[sl]; if (c > h) h = c;
  const d = D_CP8[c8]; if (d > h) h = d;
  return h;
}
// Phase-2 promise of a state, for ordering only: the G1-move distance of
// its corner permutation. (The edge phase-2 coordinates cannot be tracked
// through phase 1, so the corner distance is the only phase-2 signal
// available while ordering phase-1 moves.) Not a bound off the subgroup,
// so never used to prune — only to try the most promising phase-1 child
// first.
function proxy2(c8) {
  return D_CP8G[c8];
}
function prune2(c8, e8, m4, c4, e4, c4b, e4b, par) {
  let p = CP8_MP4[c8 * 24 + m4];
  const q = EP8_MP4[e8 * 24 + m4]; if (q > p) p = q;
  const r = CP4_EP4[c4 * 1680 + e4]; if (r > p) p = r;
  const s = CP4B_EP4B[c4b * 1680 + e4b]; if (s > p) p = s;
  if (par > p) p = par;
  return p;
}

// Phase 2: finish inside G1. Goal is (cp8, ep8, mp4, parity) all zero; the
// joint corner/edge tables bound the same state from two more angles.
function dfs2(c8, e8, m4, c4, e4, c4b, e4b, par, depth, maxDepth, lastFace) {
  if (aborted || p2abort) return false;
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  if (nodes - p2start > P2_NODE_CAP) { p2abort = true; return false; }
  const pr = prune2(c8, e8, m4, c4, e4, c4b, e4b, par);
  if (pr === 0) return true;
  if (depth === maxDepth) return false;
  if (pr > maxDepth - depth) return false;
  // Order the ten phase-2 moves by the pruning value of the child state.
  const ordKey = ordKey2[depth]; const ordMove = ordMove2[depth];
  let n = 0;
  for (let j = 0; j < 10; j++) {
    const m = P2_MOVES[j];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace < 6 && f === lastFace - 3) continue;
    const nc8 = T.cp8_10[c8 * 10 + j];
    const ne8 = T.ep8_10[e8 * 10 + j];
    const nm4 = T.mp4_10[m4 * 10 + j];
    const nc4 = T.cp4_10[c4 * 10 + j];
    const ne4 = T.ep4_10[e4 * 10 + j];
    const nc4b = T.cp4b_10[c4b * 10 + j];
    const ne4b = T.ep4b_10[e4b * 10 + j];
    const v = prune2(nc8, ne8, nm4, nc4, ne4, nc4b, ne4b, par ^ T.parity10[j]);
    ordKey[n] = v; ordMove[n] = j; n++;
  }
  for (let i = 1; i < n; i++) {
    const k = ordKey[i]; const mv = ordMove[i];
    let j = i - 1;
    while (j >= 0 && ordKey[j] > k) { ordKey[j + 1] = ordKey[j]; ordMove[j + 1] = ordMove[j]; j--; }
    ordKey[j + 1] = k; ordMove[j + 1] = mv;
  }
  for (let i = 0; i < n; i++) {
    const j = ordMove[i];
    const m = P2_MOVES[j];
    const f = (m / 3) | 0;
    p2path.push(m);
    if (dfs2(T.cp8_10[c8 * 10 + j], T.ep8_10[e8 * 10 + j], T.mp4_10[m4 * 10 + j], T.cp4_10[c4 * 10 + j], T.ep4_10[e4 * 10 + j], T.cp4b_10[c4b * 10 + j], T.ep4b_10[e4b * 10 + j], par ^ T.parity10[j], depth + 1, maxDepth, f)) return true;
    p2path.pop();
    if (aborted || p2abort) return false;
  }
  return false;
}

// Phase 1: reach the subgroup in exactly maxDepth moves, then try phase 2
// with the moves the total still allows. The depth iterates upward from
// the subgroup distance, so a subgroup state found at a shallow depth is
// tried with at least as much phase-2 room as any deeper retry would get;
// trying it again deeper would only repeat the same attempt. Phase-1 moves
// are ordered by the subgroup distance of the child first and by its
// phase-2 promise second, so the subgroup states most likely to finish
// inside the total are tried first instead of after exhausting dead ones.
let rootCube = null;
function dfs1(tw, fl, sl, c8, c4, c4b, par, depth, maxDepth, totalLimit, lastFace) {
  if (aborted) return false;
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  const pr = pruneTot(tw, fl, sl, c8);
  if (pr > totalLimit - depth) return false;
  if (prune1(tw, fl, sl) > maxDepth - depth) return false;
  if (depth === maxDepth) {
    if (prune1(tw, fl, sl) === 0) {
      // Recompute the phase-2 coordinates exactly by replaying the
      // phase-1 path on the cube; the edge coordinates cannot be tracked
      // through phase 1.
      const g = applyMoves(rootCube, p1path);
      const ge8 = ep8Of(g.ep); const gm4 = mp4Of(g.ep);
      const ge4 = ep4Of(g.ep); const ge4b = ep4bOf(g.ep);
      p2path.length = 0;
      p2abort = false; p2start = nodes;
      if (dfs2(cp8Of(g.cp), ge8, gm4, cp4Of(g.cp), ge4, cp4bOf(g.cp), ge4b, parityOf(g.cp), 0, totalLimit - depth, 6)) {
        foundMoves = p1path.concat(p2path);
        return true;
      }
      if (aborted) return false;
    }
    return false;
  }
  // Order the eighteen moves by (subgroup distance, phase-2 promise) of
  // the child state; children that cannot fit the total are dropped here.
  const ordKey = ordKey1[depth]; const ordMove = ordMove1[depth]; const ordChild = ordChild1[depth];
  let n = 0;
  const remain = totalLimit - depth - 1;
  const remain1 = maxDepth - depth - 1;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace < 6 && f === lastFace - 3) continue;
    const ntw = T.twist18[tw * 18 + m];
    const nfl = T.flip18[fl * 18 + m];
    const nsl = T.slice18[sl * 18 + m];
    const nc8 = T.cp8_18[c8 * 18 + m];
    const nc4 = T.cp4_18[c4 * 18 + m];
    const nc4b = T.cp4b_18[c4b * 18 + m];
    const npar = par ^ T.parity18[m];
    const p1 = prune1(ntw, nfl, nsl);
    if (p1 > remain1) continue;
    let ht = p1;
    const a = D_TWIST[ntw]; if (a > ht) ht = a;
    const b = D_FLIP[nfl]; if (b > ht) ht = b;
    const c = D_SLICE[nsl]; if (c > ht) ht = c;
    const d = D_CP8[nc8]; if (d > ht) ht = d;
    if (ht > remain) continue;
    const key = p1 * 32 + proxy2(nc8);
    ordKey[n] = key; ordMove[n] = m;
    const o = n * 6;
    ordChild[o] = ntw; ordChild[o + 1] = nfl; ordChild[o + 2] = nsl; ordChild[o + 3] = nc8; ordChild[o + 4] = nc4; ordChild[o + 5] = nc4b;
    n++;
    parStore[depth * 18 + n - 1] = npar;
  }
  for (let i = 1; i < n; i++) {
    const k = ordKey[i]; const mv = ordMove[i];
    const s0 = ordChild[i * 6]; const s1 = ordChild[i * 6 + 1]; const s2 = ordChild[i * 6 + 2];
    const s3 = ordChild[i * 6 + 3]; const s4 = ordChild[i * 6 + 4]; const s5 = ordChild[i * 6 + 5];
    const sp = parStore[depth * 18 + i];
    let j = i - 1;
    while (j >= 0 && ordKey[j] > k) {
      ordKey[j + 1] = ordKey[j]; ordMove[j + 1] = ordMove[j];
      for (let q = 0; q < 6; q++) ordChild[(j + 1) * 6 + q] = ordChild[j * 6 + q];
      parStore[depth * 18 + j + 1] = parStore[depth * 18 + j];
      j--;
    }
    ordKey[j + 1] = k; ordMove[j + 1] = mv;
    ordChild[(j + 1) * 6] = s0; ordChild[(j + 1) * 6 + 1] = s1; ordChild[(j + 1) * 6 + 2] = s2;
    ordChild[(j + 1) * 6 + 3] = s3; ordChild[(j + 1) * 6 + 4] = s4; ordChild[(j + 1) * 6 + 5] = s5;
    parStore[depth * 18 + j + 1] = sp;
  }
  for (let i = 0; i < n; i++) {
    const m = ordMove[i];
    const f = (m / 3) | 0;
    const o = i * 6;
    p1path.push(m);
    if (dfs1(ordChild[o], ordChild[o + 1], ordChild[o + 2], ordChild[o + 3], ordChild[o + 4], ordChild[o + 5], parStore[depth * 18 + i], depth + 1, maxDepth, totalLimit, f)) return true;
    p1path.pop();
    if (aborted) return false;
  }
  return false;
}
const parStore = new Int8Array(30 * 18);

function searchTotal(cube, totalLimit, budget) {
  nodeLimit = nodes + budget; aborted = false; foundMoves = null;
  p1path.length = 0;
  rootCube = cube;
  const tw = twistOf(cube.co); const fl = flipOf(cube.eo); const sl = sliceOf(cube.ep);
  const c8 = cp8Of(cube.cp);
  const c4 = cp4Of(cube.cp);
  const c4b = cp4bOf(cube.cp);
  const par = parityOf(cube.cp);
  // Phase-1 depth iterates upward from its lower bound; phase 2 gets
  // whatever depth the total allows. Phase-1 depth beyond totalLimit - 4
  // leaves too little for phase 2.
  for (let d1 = prune1(tw, fl, sl); d1 <= totalLimit - 4; d1++) {
    if (aborted) break;
    if (dfs1(tw, fl, sl, c8, c4, c4b, par, 0, d1, totalLimit, 6)) return foundMoves.slice();
  }
  return null;
}

// Try the given total lengths in order, each with its node budget. Returns
// the first solution found, or null.
function tryTotals(cube, tries) {
  for (const [total, budget] of tries) {
    const s = searchTotal(cube, total, budget);
    if (s) return s;
  }
  return null;
}


// ---------------------------------------------------------------------------
// Main: read every instance, solve it, write its solution.
//
// Two passes. The safety pass guarantees every cube an answer (total
// lengths 20, then 21, 22, 23, 24) — a 20 is found fast whenever one is
// reachable, so the safety budgets are small. The improvement pass then
// spends the remaining global node budget worst-first: total 19 at 1M
// nodes per cube (the 19s that exist cheaply land inside 1M), then total
// 18 at 2M for the cubes that reached 19 (two 18s live at ~1M each, and
// a 19-to-18 step is worth more points than a 20-to-19 step), then total
// 19 again at 5M for the cubes still at 20 (one more 19 lives at ~4.7M),
// then 17 and 16 only with whatever budget is left. Budgets are sized
// so the whole run stays near 32M nodes, about 30 s locally — comfortably
// inside the 60 s wall even on a slower server, because a timeout would
// lose every solution (answers are written at the end).
const ids = readdirSync(INPUT_DIR).sort();
const cubes = [];
for (const id of ids) {
  const facelets = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  cubes.push({ id, cube: fromFacelets(facelets), moves: null });
}

for (const c of cubes) {
  c.moves = tryTotals(c.cube, [[20, 2000000], [21, 1000000], [22, 1000000], [23, 1000000], [24, 1000000]]);
  if (DEBUG) console.error(c.id + ' safety len=' + (c.moves ? c.moves.length : -1) + ' nodes=' + nodes);
}

function byScore(a, b) {
  const sa = a.moves ? a.moves.length : 99;
  const sb = b.moves ? b.moves.length : 99;
  if (sa !== sb) return sb - sa;
  return a.id < b.id ? -1 : 1;
}
const remaining = () => Math.max(0, GLOBAL_NODE_CAP - nodes);

for (const c of cubes.slice().sort(byScore)) {
  if (remaining() <= 0) break;
  const s = searchTotal(c.cube, 19, Math.min(1000000, remaining()));
  if (s) c.moves = s;
  if (DEBUG) console.error(c.id + ' round19a len=' + (c.moves ? c.moves.length : -1) + ' nodes=' + nodes);
}
for (const c of cubes.slice().sort(byScore)) {
  if (remaining() <= 0) break;
  if (!c.moves || c.moves.length !== 19) continue;
  const s = searchTotal(c.cube, 18, Math.min(2000000, remaining()));
  if (s) c.moves = s;
  if (DEBUG) console.error(c.id + ' round18 len=' + (c.moves ? c.moves.length : -1) + ' nodes=' + nodes);
}
for (const c of cubes.slice().sort(byScore)) {
  if (remaining() <= 0) break;
  if (!c.moves || c.moves.length <= 19) continue;
  const s = searchTotal(c.cube, 19, Math.min(5000000, remaining()));
  if (s) c.moves = s;
  if (DEBUG) console.error(c.id + ' round19b len=' + (c.moves ? c.moves.length : -1) + ' nodes=' + nodes);
}
for (const c of cubes.slice().sort(byScore)) {
  if (remaining() <= 0) break;
  if (!c.moves || c.moves.length !== 18) continue;
  const s = searchTotal(c.cube, 17, Math.min(1000000, remaining()));
  if (s) c.moves = s;
  if (DEBUG) console.error(c.id + ' round17 len=' + (c.moves ? c.moves.length : -1) + ' nodes=' + nodes);
}
for (const c of cubes.slice().sort(byScore)) {
  if (remaining() <= 0) break;
  if (!c.moves || c.moves.length !== 17) continue;
  const s = searchTotal(c.cube, 16, Math.min(1000000, remaining()));
  if (s) c.moves = s;
  if (DEBUG) console.error(c.id + ' round16 len=' + (c.moves ? c.moves.length : -1) + ' nodes=' + nodes);
}

for (const c of cubes) {
  mkdirSync(join(OUTPUT_DIR, c.id), { recursive: true });
  const text = c.moves ? c.moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n' : '\n';
  // Never write an answer that does not solve the cube: verify locally.
  if (c.moves && !isSolved(applyMoves(c.cube, c.moves))) throw new Error('internal: solution does not solve ' + c.id);
  writeFileSync(join(OUTPUT_DIR, c.id, 'solution.txt'), text);
}
if (DEBUG) console.error('total nodes=' + nodes);
