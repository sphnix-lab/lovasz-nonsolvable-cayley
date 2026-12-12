'use strict';

/**
 * Workstream 2B: Large-Order Targeted Verification on
 *   PSL(2, 11) (order 660,   |B_11| = 55,  index 12, k = 5)
 *   PSL(2, 13) (order 1,092, |B_13| = 78,  index 14, k = 6, including bipartite B_13!)
 *   PSL(2, 16) (order 4,080, |B_16| = 240, index 17, k = 15)
 *
 * Tests BOTH:
 *   (A) Deterministic 1-pass Borel Coset-Lifting Algorithm (Theorem A) on diverse
 *       Borel-generating minimal symmetric generating sets (including bipartite B_13!).
 *   (B) Diverse non-Borel sparse minimal symmetric generating sets (rank-2 cubic (2,s),
 *       3-involution cubic, rank-2 quartic) with full independent verification and
 *       Borel/cyclic coset transition profiling.
 */

const fs = require('fs');
const path = require('path');

class FiniteField {
  constructor(p, poly) {
    this.p = p;
    this.f = poly ? poly.length - 1 : 1;
    this.q = Math.pow(p, this.f);
    this.poly = poly || [0, 1];
    const f = this.f, q = this.q;
    this.addTbl = new Int32Array(q * q);
    this.subTbl = new Int32Array(q * q);
    this.mulTbl = new Int32Array(q * q);
    this.invTbl = new Int32Array(q).fill(-1);
    this.negTbl = new Int32Array(q);
    const toVec = x => { const v = new Int32Array(f); for (let i = 0; i < f; i++) { v[i] = x % p; x = Math.floor(x / p); } return v; };
    const fromVec = v => { let x = 0, m = 1; for (let i = 0; i < f; i++) { x += ((v[i] % p + p) % p) * m; m *= p; } return x; };
    const vecs = Array.from({ length: q }, (_, i) => toVec(i));
    for (let a = 0; a < q; a++) {
      const va = vecs[a], vn = new Int32Array(f);
      for (let i = 0; i < f; i++) vn[i] = (p - va[i]) % p;
      this.negTbl[a] = fromVec(vn);
      for (let b = 0; b < q; b++) {
        const vb = vecs[b], vadd = new Int32Array(f), vsub = new Int32Array(f);
        for (let i = 0; i < f; i++) {
          vadd[i] = (va[i] + vb[i]) % p;
          vsub[i] = (va[i] - vb[i] + p) % p;
        }
        this.addTbl[a * q + b] = fromVec(vadd);
        this.subTbl[a * q + b] = fromVec(vsub);
        const prod = new Int32Array(2 * f);
        for (let i = 0; i < f; i++) for (let j = 0; j < f; j++) prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p;
        for (let deg = 2 * f - 2; deg >= f; deg--) {
          const c = prod[deg];
          if (c !== 0) for (let k = 0; k <= f; k++) prod[deg - f + k] = (prod[deg - f + k] - c * this.poly[k] % p + p) % p;
        }
        const res = fromVec(prod.subarray(0, f));
        this.mulTbl[a * q + b] = res;
        if (res === 1) this.invTbl[a] = b;
      }
    }
    this.eta = new Int8Array(q);
    if (p > 2) {
      this.eta.fill(-1); this.eta[0] = 0;
      for (let a = 1; a < q; a++) this.eta[this.mulTbl[a * q + a]] = 1;
    }
  }
  add(a, b) { return this.addTbl[a * this.q + b]; }
  sub(a, b) { return this.subTbl[a * this.q + b]; }
  mul(a, b) { return this.mulTbl[a * this.q + b]; }
  neg(a) { return this.negTbl[a]; }
  inv(a) { return this.invTbl[a]; }
}

class PSL2 {
  constructor(q) {
    this.q = q;
    this.F = q === 11 ? new FiniteField(11, null) :
             q === 13 ? new FiniteField(13, null) :
             q === 16 ? new FiniteField(2, [1, 1, 0, 0, 1]) : null;
    if (!this.F) throw new Error(`Unsupported q=${q}`);
    this.d = (q % 2 === 1) ? 2 : 1;
    this.k = (q - 1) / this.d;
    this.INF = q;
    this._buildElements();
  }

  canonMat(a, b, c, d) {
    const F = this.F;
    if (this.d === 1) return [a, b, c, d];
    const na = F.neg(a), nb = F.neg(b), nc = F.neg(c), nd = F.neg(d);
    if (a !== na) return a < na ? [a, b, c, d] : [na, nb, nc, nd];
    if (b !== nb) return b < nb ? [a, b, c, d] : [na, nb, nc, nd];
    if (c !== nc) return c < nc ? [a, b, c, d] : [na, nb, nc, nd];
    return d <= nd ? [a, b, c, d] : [na, nb, nc, nd];
  }

  packKey(M) {
    const q = this.q;
    return (((M[0] * q + M[1]) * q + M[2]) * q + M[3]);
  }

  _buildElements() {
    const F = this.F, q = this.q;
    this.mats = [];
    this.keyToId = new Map();

    const addMat = (a, b, c, d) => {
      const M = this.canonMat(a, b, c, d);
      const key = this.packKey(M);
      if (!this.keyToId.has(key)) {
        this.keyToId.set(key, this.mats.length);
        this.mats.push(M);
      }
    };

    // Put identity first, and all Borel elements 0..|B_q|-1 first!
    addMat(1, 0, 0, 1);
    for (let a = 1; a < q; a++) {
      const ainv = F.inv(a);
      for (let b = 0; b < q; b++) addMat(a, b, 0, ainv);
    }
    this.borelOrder = this.mats.length;

    // Now all elements with c != 0
    for (let a = 0; a < q; a++) {
      for (let c = 1; c < q; c++) {
        const cinv = F.inv(c);
        for (let d = 0; d < q; d++) {
          const b = F.mul(F.sub(F.mul(a, d), 1), cinv);
          addMat(a, b, c, d);
        }
      }
    }
    this.n = this.mats.length;
    const expected = q * (q * q - 1) / this.d;
    if (this.n !== expected) throw new Error(`Order mismatch: got ${this.n}, expected ${expected}`);

    // Precompute inverses, element orders, and Borel coset z = M(inf)
    this.inv = new Int32Array(this.n);
    this.elemOrder = new Int32Array(this.n);
    this.cosetOf = new Int32Array(this.n); // 0..q-1 for F_q, q for INF
    for (let i = 0; i < this.n; i++) {
      const M = this.mats[i];
      this.inv[i] = this.idOf(M[3], F.neg(M[1]), F.neg(M[2]), M[0]);
      this.cosetOf[i] = (M[2] === 0) ? this.INF : F.mul(M[0], F.inv(M[2]));
    }
    for (let i = 0; i < this.n; i++) {
      let cur = i, ord = 1;
      while (cur !== 0) { cur = this.mul(cur, i); ord++; }
      this.elemOrder[i] = ord;
    }

    // Coset representatives g_z
    this.gRepId = new Int32Array(q + 1);
    for (let z = 0; z < q; z++) this.gRepId[z] = this.idOf(z, F.neg(1), 1, 0);
    this.gRepId[this.INF] = 0; // identity

    // Precompute coset lists
    this.cosets = Array.from({ length: q + 1 }, () => []);
    for (let i = 0; i < this.n; i++) this.cosets[this.cosetOf[i]].push(i);
  }

  idOf(a, b, c, d) {
    const M = this.canonMat(a, b, c, d);
    return this.keyToId.get(this.packKey(M));
  }

  mul(i, j) {
    const F = this.F;
    const A = this.mats[i], B = this.mats[j];
    const a = F.add(F.mul(A[0], B[0]), F.mul(A[1], B[2]));
    const b = F.add(F.mul(A[0], B[1]), F.mul(A[1], B[3]));
    const c = F.add(F.mul(A[2], B[0]), F.mul(A[3], B[2]));
    const d = F.add(F.mul(A[2], B[1]), F.mul(A[3], B[3]));
    return this.idOf(a, b, c, d);
  }

  // Symmetric closure of generator list (excluding identity)
  symClosure(gens) {
    const set = new Set();
    for (const g of gens) {
      if (g === 0) continue;
      set.add(g);
      set.add(this.inv[g]);
    }
    return Array.from(set).sort((a, b) => a - b);
  }

  // Atomic pairs from symmetric set S
  atomicPairsOf(S) {
    const pairs = [];
    const seen = new Set();
    for (const x of S) {
      if (seen.has(x)) continue;
      const ix = this.inv[x];
      seen.add(x); seen.add(ix);
      pairs.push(ix === x ? [x] : [x, ix]);
    }
    return pairs;
  }

  subgroupSize(gens) {
    const vis = new Uint8Array(this.n);
    vis[0] = 1;
    const q = [0];
    let head = 0;
    while (head < q.length) {
      const u = q[head++];
      for (let i = 0; i < gens.length; i++) {
        const v = this.mul(u, gens[i]);
        if (!vis[v]) { vis[v] = 1; q.push(v); }
      }
    }
    return q.length;
  }

  isMSGS(S) {
    if (this.subgroupSize(S) !== this.n) return false;
    const pairs = this.atomicPairsOf(S);
    for (let i = 0; i < pairs.length; i++) {
      const sub = [];
      for (let j = 0; j < pairs.length; j++) if (j !== i) sub.push(...pairs[j]);
      if (this.subgroupSize(sub) === this.n) return false;
    }
    return true;
  }

  verifyCycle(S, cycle) {
    if (!cycle || cycle.length !== this.n) return { ok: false, reason: 'wrong length' };
    const inS = new Uint8Array(this.n);
    for (const s of S) {
      if (s === 0) return { ok: false, reason: 'identity in S' };
      inS[s] = 1;
    }
    for (const s of S) if (!inS[this.inv[s]]) return { ok: false, reason: 'S not symmetric' };
    const seen = new Uint8Array(this.n);
    for (let i = 0; i < this.n; i++) {
      const u = cycle[i];
      if (u < 0 || u >= this.n || seen[u]) return { ok: false, reason: `dup/invalid ${u}` };
      seen[u] = 1;
      const v = cycle[(i + 1) % this.n];
      const diff = this.mul(this.inv[u], v);
      if (!inS[diff]) return { ok: false, reason: `non-edge at ${i}` };
    }
    return { ok: true };
  }

  borelProfile(cycle) {
    const n = this.n;
    const cSeq = cycle.map(v => this.cosetOf[v]);
    let startIdx = 0;
    for (let i = 0; i < n; i++) {
      if (cSeq[i] !== cSeq[(i + n - 1) % n]) { startIdx = i; break; }
    }
    const segs = [];
    let curLen = 1;
    for (let step = 1; step <= n; step++) {
      const prev = cSeq[(startIdx + step - 1) % n];
      const curr = cSeq[(startIdx + step) % n];
      if (step < n && curr === prev) curLen++;
      else { segs.push(curLen); curLen = 1; }
    }
    return {
      numSegments: segs.length,
      revisitsPerCoset: Number((segs.length / (this.q + 1)).toFixed(2)),
      maxSeg: Math.max(...segs),
      avgSeg: Number((n / segs.length).toFixed(2)),
      is1Pass: segs.length === this.q + 1 && Math.max(...segs) === this.borelOrder
    };
  }
}

// Fast fixed-endpoint Hamiltonian path inside Borel subgroup B_q (ids 0..borelOrder-1)
function findBorelHamPath(G, S_B, target, seedOffset = 0) {
  const h = G.borelOrder;
  const deg = S_B.length;
  const adj = Array.from({ length: h }, (_, v) => S_B.map(s => G.mul(v, s)));

  // For cubic B_q (deg === 3), try fast forced-move DFS first!
  if (deg === 3 && h <= 100) {
    const vis = new Uint8Array(h); vis[0] = 1;
    const path = new Int32Array(h); path[0] = 0;
    let nodes = 0;
    function dfs(depth, cur) {
      if (++nodes > 400000) return false;
      if (depth === h - 1) {
        if (adj[cur].includes(target)) { path[depth] = target; return true; }
        return false;
      }
      let forced = -1;
      for (const nb of adj[cur]) {
        if (vis[nb] || nb === target) continue;
        let rem = 0;
        for (const nn of adj[nb]) if (!vis[nn]) rem++;
        if (rem === 0) return false;
        if (rem === 1) { if (forced !== -1) return false; forced = nb; }
      }
      const cands = forced !== -1 ? [forced] : adj[cur].filter(nb => !vis[nb] && nb !== target);
      for (const nb of cands) {
        vis[nb] = 1; path[depth] = nb;
        if (dfs(depth + 1, nb)) return true;
        vis[nb] = 0;
      }
      return false;
    }
    if (dfs(1, 0)) return Array.from(path);
  }

  // General dummy-vertex Posa rotation with cycle-opening and lastEnd avoidance
  const N = h + 1;
  const adjN = Array.from({ length: N }, (_, v) => v < h ? adj[v].slice() : [0, target]);
  adjN[0].push(h);
  adjN[target].push(h);
  const isAdj = (u, v) => adjN[u].includes(v);

  let seed = (target * 2654435761 + h * 131 + seedOffset * 977) >>> 0;
  function rand() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed >>> 0; }

  const path = new Int32Array(N);
  const pos = new Int32Array(N);
  const tmpPath = new Int32Array(N);

  function hasUnvis(v) {
    const a = adjN[v];
    for (let i = 0; i < a.length; i++) if (pos[a[i]] === -1) return true;
    return false;
  }
  function revSuffix(fromIdx, len) {
    let l = fromIdx, r = len - 1;
    while (l < r) {
      const vl = path[l], vr = path[r];
      path[l] = vr; path[r] = vl;
      pos[vr] = l; pos[vl] = r;
      l++; r--;
    }
  }

  const maxRot = Math.max(5000, N * 60);
  for (let attempt = 0; attempt < 250; attempt++) {
    pos.fill(-1);
    const start = attempt === 0 ? h : (rand() % N);
    path[0] = start; pos[start] = 0;
    let len = 1, rotCount = 0, lastEnd = -1;

    while (rotCount < maxRot) {
      if (len === N) {
        const vStart = path[0], vEnd = path[N - 1];
        if (isAdj(vEnd, vStart)) {
          const idxH = pos[h];
          const res = new Array(h);
          for (let k = 1; k < N; k++) res[k - 1] = path[(idxH + k) % N];
          if (res[0] === target) res.reverse();
          if (res[0] === 0 && res[h - 1] === target) return res;
        }
        const aT = adjN[vEnd];
        let closeIdx = -1, chosenIdx = -1, candCount = 0;
        for (let j = 0; j < aT.length; j++) {
          const wi = pos[aT[j]];
          if (wi >= N - 2) continue;
          const newEnd = path[wi + 1];
          if (isAdj(newEnd, vStart)) { closeIdx = wi; break; }
          if (newEnd !== lastEnd || aT.length <= 2) { candCount++; if (rand() % candCount === 0) chosenIdx = wi; }
        }
        if (closeIdx !== -1) {
          revSuffix(closeIdx + 1, N);
          const idxH = pos[h];
          const res = new Array(h);
          for (let k = 1; k < N; k++) res[k - 1] = path[(idxH + k) % N];
          if (res[0] === target) res.reverse();
          if (res[0] === 0 && res[h - 1] === target) return res;
        }
        if (chosenIdx === -1) {
          for (let j = 0; j < aT.length; j++) { const wi = pos[aT[j]]; if (wi < N - 2) { chosenIdx = wi; break; } }
        }
        if (chosenIdx === -1) break;
        lastEnd = vEnd; revSuffix(chosenIdx + 1, N); rotCount++;
        if ((rotCount & 15) === 0) { revSuffix(0, N); lastEnd = -1; }
        continue;
      }

      const vEnd = path[len - 1], aT = adjN[vEnd];
      let bestU = -1, bestDeg = 1e9, ties = 0;
      for (let j = 0; j < aT.length; j++) {
        const u = aT[j];
        if (pos[u] !== -1) continue;
        let d = 0; const aU = adjN[u];
        for (let k = 0; k < aU.length; k++) if (pos[aU[k]] === -1) d++;
        if (d < bestDeg) { bestDeg = d; bestU = u; ties = 1; }
        else if (d === bestDeg && rand() % (++ties) === 0) bestU = u;
      }
      if (bestU !== -1) { path[len] = bestU; pos[bestU] = len; len++; lastEnd = -1; continue; }

      const vStart = path[0];
      if (hasUnvis(vStart)) { revSuffix(0, len); lastEnd = -1; continue; }

      if (len >= 3 && isAdj(vEnd, vStart)) {
        let openI = -1, openTies = 0;
        for (let i = 0; i < len; i++) {
          if (hasUnvis(path[i])) { openTies++; if (rand() % openTies === 0) openI = i; }
        }
        if (openI !== -1) {
          const shift = (openI + 1) % len;
          if (shift !== 0) {
            for (let i = 0; i < len; i++) tmpPath[i] = path[(shift + i) % len];
            for (let i = 0; i < len; i++) { const v = tmpPath[i]; path[i] = v; pos[v] = i; }
          }
          lastEnd = -1; continue;
        }
      }

      let extIdx = -1, extTies = 0, chosenIdx = -1, candCount = 0;
      for (let j = 0; j < aT.length; j++) {
        const wi = pos[aT[j]];
        if (wi < 0 || wi >= len - 2) continue;
        const newEnd = path[wi + 1];
        if (hasUnvis(newEnd)) { extTies++; if (rand() % extTies === 0) extIdx = wi; }
        if (newEnd !== lastEnd || aT.length <= 2) { candCount++; if (rand() % candCount === 0) chosenIdx = wi; }
      }
      const pick = extIdx !== -1 ? extIdx : chosenIdx;
      if (pick === -1) { revSuffix(0, len); lastEnd = -1; rotCount++; continue; }
      lastEnd = vEnd; revSuffix(pick + 1, len); rotCount++;
      if ((rotCount & 31) === 0) { revSuffix(0, len); lastEnd = -1; }
    }
  }
  return null;
}

/**
 * Deterministic 1-pass Borel Coset-Lifting Construction (Theorem A)!
 * Uses exact Paley/arithmetic ordering (INF, 0, 1, ..., q-1) so even bipartite B_13 lifts deterministically!
 */
function deterministicBorelLift(G, S) {
  const t0 = Date.now();
  const S_B = S.filter(s => s < G.borelOrder);
  const S_out = S.filter(s => s >= G.borelOrder);
  if (G.subgroupSize(S_B) !== G.borelOrder || S_out.length === 0) {
    return { ok: false, reason: 'not_borel_generating' };
  }

  // Check if Cay(B_q, S_B) is bipartite
  const colorB = new Int8Array(G.borelOrder).fill(-1);
  colorB[0] = 0;
  const qBfs = [0];
  let isBip = true;
  while (qBfs.length && isBip) {
    const u = qBfs.shift();
    for (const s of S_B) {
      const v = G.mul(u, s);
      if (colorB[v] === -1) { colorB[v] = 1 - colorB[u]; qBfs.push(v); }
      else if (colorB[v] === colorB[u]) { isBip = false; break; }
    }
  }

  // Color all vertices of G relative to coset representative g_z (if bipartite)
  const vColor = new Int8Array(G.n);
  if (isBip) {
    for (let z = 0; z <= G.q; z++) {
      const gz = G.gRepId[z];
      for (let h = 0; h < G.borelOrder; h++) {
        vColor[G.mul(gz, h)] = colorB[h];
      }
    }
  }

  // Pick a single bridge generator w in S_out
  const w = S_out[0];
  const m = G.q + 1;
  // Exact coset ordering: [INF, 0, 1, ..., q-1]
  // For q = 13 (prime === 1 mod 4), every difference z_{i+1} - z_i = 1 is a square, so prod(eps_w) = +1!
  const zOrder = [G.INF];
  for (let z = 0; z < G.q; z++) zOrder.push(z);

  // Collect exact w-bridge sets E_w(C_{z_i} -> C_{z_{i+1}})
  const bridgeSets = [];
  for (let i = 0; i < m; i++) {
    const c1 = zOrder[i], c2 = zOrder[(i + 1) % m];
    const brs = [];
    for (const x of G.cosets[c1]) {
      const y = G.mul(x, w);
      if (G.cosetOf[y] === c2) brs.push({ x, y });
    }
    if (brs.length !== G.k) throw new Error(`Bridge set size ${brs.length} != k=${G.k}`);
    bridgeSets.push(brs);
  }

  // Deterministically select bridges v_0, ..., v_{m-1}
  const chosen = new Array(m);
  if (isBip) {
    // Pick v_0 with color 0; then at each step i >= 1, pick any bridge with color 1 - vColor[u_i]!
    chosen[0] = bridgeSets[0].find(b => vColor[b.x] === 0);
    for (let i = 1; i < m; i++) {
      const u_i = chosen[i - 1].y;
      const wantCol = 1 - vColor[u_i];
      chosen[i] = bridgeSets[i].find(b => vColor[b.x] === wantCol);
      if (!chosen[i] || chosen[i].x === u_i) {
        return { ok: false, reason: `bipartite_bridge_fail_at_${i}` };
      }
    }
    // Verify closing coset 0 automatically has opposite colors!
    const u0 = chosen[m - 1].y;
    if (vColor[u0] === vColor[chosen[0].x]) {
      return { ok: false, reason: 'closing_parity_mismatch' };
    }
  } else {
    // Non-bipartite, k >= 3: greedy deterministic selection!
    chosen[0] = bridgeSets[0][0];
    for (let i = 1; i < m - 1; i++) {
      const u_i = chosen[i - 1].y;
      chosen[i] = bridgeSets[i].find(b => b.x !== u_i);
    }
    const uLast = chosen[m - 2].y;
    const v0 = chosen[0].x;
    // Last bridge must avoid BOTH uLast and v0 * w^-1 (i.e., b.y !== v0)!
    chosen[m - 1] = bridgeSets[m - 1].find(b => b.x !== uLast && b.y !== v0);
    if (!chosen[m - 1]) return { ok: false, reason: 'last_bridge_fail' };
  }

  // Construct fiber Hamiltonian paths (translated from B_q)
  const fullCycle = [];
  const pathCache = new Map();
  for (let i = 0; i < m; i++) {
    const u_i = chosen[(i + m - 1) % m].y;
    const v_i = chosen[i].x;
    const diff = G.mul(G.inv[u_i], v_i);
    if (diff >= G.borelOrder || diff === 0) return { ok: false, reason: `bad_diff_at_${i}` };
    let basePath = pathCache.get(diff);
    if (!basePath) {
      basePath = findBorelHamPath(G, S_B, diff, i);
      if (!basePath) return { ok: false, reason: `fiber_path_fail_diff_${diff}` };
      pathCache.set(diff, basePath);
    }
    for (const h of basePath) fullCycle.push(G.mul(u_i, h));
  }

  const vCheck = G.verifyCycle(S, fullCycle);
  if (!vCheck.ok) return { ok: false, reason: `verify_fail: ${vCheck.reason}` };
  const prof = G.borelProfile(fullCycle);
  return {
    ok: true,
    isBipartiteFiber: isBip,
    uniqueFiberPathsSolved: pathCache.size,
    borelProfile: prof,
    elapsedMs: Date.now() - t0
  };
}

// Fast Posa Hamiltonian Cycle finder with cycle-opening & lastEnd avoidance (handles cubic graphs up to order 4080!)
function findGeneralHamCycle(G, S, seed = 1, maxRestarts = 200) {
  const t0 = Date.now();
  const n = G.n;
  const deg = S.length;
  const adj = new Int32Array(n * deg);
  for (let v = 0; v < n; v++) {
    for (let j = 0; j < deg; j++) adj[v * deg + j] = G.mul(v, S[j]);
  }

  function isAdj(u, v) {
    const base = u * deg;
    for (let j = 0; j < deg; j++) if (adj[base + j] === v) return true;
    return false;
  }

  let rng = (seed * 2654435761 + n * 17) >>> 0;
  function rand() { rng ^= rng << 13; rng ^= rng >>> 17; rng ^= rng << 5; return rng >>> 0; }

  const path = new Int32Array(n);
  const pos = new Int32Array(n);
  const tmpPath = new Int32Array(n);

  function hasUnvis(v) {
    const base = v * deg;
    for (let j = 0; j < deg; j++) if (pos[adj[base + j]] === -1) return true;
    return false;
  }
  function revSuffix(fromIdx, len) {
    let l = fromIdx, r = len - 1;
    while (l < r) {
      const vl = path[l], vr = path[r];
      path[l] = vr; path[r] = vl;
      pos[vr] = l; pos[vl] = r;
      l++; r--;
    }
  }

  const maxRot = Math.max(8000, n * 40);

  for (let attempt = 0; attempt < maxRestarts; attempt++) {
    pos.fill(-1);
    const start = attempt === 0 ? 0 : (rand() % n);
    path[0] = start; pos[start] = 0;
    let len = 1, rotCount = 0, lastEnd = -1;

    while (rotCount < maxRot) {
      if (len === n) {
        const vStart = path[0], vEnd = path[n - 1];
        if (isAdj(vEnd, vStart)) {
          const cyc = Array.from(path);
          const vCheck = G.verifyCycle(S, cyc);
          if (vCheck.ok) return { ok: true, cycle: cyc, attempts: attempt + 1, elapsedMs: Date.now() - t0 };
        }
        const base = vEnd * deg;
        let closeIdx = -1, chosenIdx = -1, candCount = 0;
        for (let j = 0; j < deg; j++) {
          const wi = pos[adj[base + j]];
          if (wi >= n - 2) continue;
          const newEnd = path[wi + 1];
          if (isAdj(newEnd, vStart)) { closeIdx = wi; break; }
          if (newEnd !== lastEnd || deg <= 2) { candCount++; if (rand() % candCount === 0) chosenIdx = wi; }
        }
        if (closeIdx !== -1) {
          revSuffix(closeIdx + 1, n);
          const cyc = Array.from(path);
          const vCheck = G.verifyCycle(S, cyc);
          if (vCheck.ok) return { ok: true, cycle: cyc, attempts: attempt + 1, elapsedMs: Date.now() - t0 };
        }
        if (chosenIdx === -1) {
          for (let j = 0; j < deg; j++) { const wi = pos[adj[base + j]]; if (wi < n - 2) { chosenIdx = wi; break; } }
        }
        if (chosenIdx === -1) break;
        lastEnd = vEnd; revSuffix(chosenIdx + 1, n); rotCount++;
        if ((rotCount & 15) === 0) { revSuffix(0, n); lastEnd = -1; }
        continue;
      }

      const vEnd = path[len - 1], base = vEnd * deg;
      let bestU = -1, bestDeg = 1e9, ties = 0;
      for (let j = 0; j < deg; j++) {
        const u = adj[base + j];
        if (pos[u] !== -1) continue;
        let d = 0; const uBase = u * deg;
        for (let k = 0; k < deg; k++) if (pos[adj[uBase + k]] === -1) d++;
        if (d < bestDeg) { bestDeg = d; bestU = u; ties = 1; }
        else if (d === bestDeg && rand() % (++ties) === 0) bestU = u;
      }
      if (bestU !== -1) { path[len] = bestU; pos[bestU] = len; len++; lastEnd = -1; continue; }

      const vStart = path[0];
      if (hasUnvis(vStart)) { revSuffix(0, len); lastEnd = -1; continue; }

      if (len >= 3 && isAdj(vEnd, vStart)) {
        let openI = -1, openTies = 0;
        for (let i = 0; i < len; i++) {
          if (hasUnvis(path[i])) { openTies++; if (rand() % openTies === 0) openI = i; }
        }
        if (openI !== -1) {
          const shift = (openI + 1) % len;
          if (shift !== 0) {
            for (let i = 0; i < len; i++) tmpPath[i] = path[(shift + i) % len];
            for (let i = 0; i < len; i++) { const v = tmpPath[i]; path[i] = v; pos[v] = i; }
          }
          lastEnd = -1; continue;
        }
      }

      let extIdx = -1, extTies = 0, chosenIdx = -1, candCount = 0;
      for (let j = 0; j < deg; j++) {
        const wi = pos[adj[base + j]];
        if (wi < 0 || wi >= len - 2) continue;
        const newEnd = path[wi + 1];
        if (hasUnvis(newEnd)) { extTies++; if (rand() % extTies === 0) extIdx = wi; }
        if (newEnd !== lastEnd || deg <= 2) { candCount++; if (rand() % candCount === 0) chosenIdx = wi; }
      }
      const pick = extIdx !== -1 ? extIdx : chosenIdx;
      if (pick === -1) { revSuffix(0, len); lastEnd = -1; rotCount++; continue; }
      lastEnd = vEnd; revSuffix(pick + 1, len); rotCount++;
      if ((rotCount & 31) === 0) { revSuffix(0, len); lastEnd = -1; }
    }
  }
  return { ok: false, elapsedMs: Date.now() - t0 };
}

// Helper to sample diverse Borel-generating MSGS and non-Borel sparse MSGS
function runForPSL2(q) {
  console.log(`\n=============================================================`);
  console.log(`PSL(2, ${q}) Construction & Verification`);
  console.log(`=============================================================`);
  const tBuild = Date.now();
  const G = new PSL2(q);
  console.log(`Built PSL(2,${q}): order=${G.n}, |B_${q}|=${G.borelOrder}, index=${q + 1}, k=${G.k} [${Date.now() - tBuild}ms]`);

  let rng = (q * 1234567 + 89) >>> 0;
  function rand() { rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0; return rng; }

  // Group elements by order inside B_q and outside B_q
  const borelByOrd = {};
  const outByOrd = {};
  for (let i = 1; i < G.n; i++) {
    const o = G.elemOrder[i];
    const map = (i < G.borelOrder) ? borelByOrd : outByOrd;
    if (!map[o]) map[o] = [];
    map[o].push(i);
  }
  console.log(`  Orders in B_${q}:`, Object.fromEntries(Object.entries(borelByOrd).map(([k, v]) => [k, v.length])));
  console.log(`  Orders outside B_${q}:`, Object.fromEntries(Object.entries(outByOrd).map(([k, v]) => [k, v.length])));

  const borelCases = [];
  const seenSig = new Set();

  // Helper to try adding a Borel-generating MSGS
  function tryBorelCase(label, bGens, wGen) {
    const S_B = G.symClosure(bGens);
    if (G.subgroupSize(S_B) !== G.borelOrder) return false;
    const S = G.symClosure([...bGens, wGen]);
    if (!G.isMSGS(S)) return false;
    const sig = S.join(',');
    if (seenSig.has(sig)) return false;
    seenSig.add(sig);

    const pairs = G.atomicPairsOf(S);
    const res = deterministicBorelLift(G, S);
    const entry = {
      label,
      rank: pairs.length,
      degree: S.length,
      fiberDegree: S_B.length,
      orders: pairs.map(p => G.elemOrder[p[0]]),
      wOrder: G.elemOrder[wGen],
      ...res
    };
    borelCases.push(entry);
    console.log(`  [BOREL LIFT] ${label} | rank=${entry.rank} deg=${entry.degree} fiberDeg=${entry.fiberDegree} ord=${JSON.stringify(entry.orders)} bipFiber=${entry.isBipartiteFiber} -> ok=${entry.ok} 1pass=${entry.borelProfile?.is1Pass} [${entry.elapsedMs}ms]`);
    return true;
  }

  // Build diverse Borel-generating MSGS tailored to q = 11, 13, 16!
  const outAll = [];
  for (let i = G.borelOrder; i < G.n; i++) outAll.push(i);
  const pickRand = arr => arr[rand() % arr.length];

  if (q === 11) {
    // B_11 = C_11 : C_5 (ord 55, non-bipartite): generated by (5,5) or (11,5)
    for (let t = 0; t < 200 && borelCases.length < 3; t++) {
      tryBorelCase(`B11_(5,5)+out_${borelCases.length}`, [pickRand(borelByOrd[5]), pickRand(borelByOrd[5])], pickRand(outAll));
    }
    for (let t = 0; t < 200 && borelCases.length < 5; t++) {
      tryBorelCase(`B11_(11,5)+out_${borelCases.length}`, [pickRand(borelByOrd[11]), pickRand(borelByOrd[5])], pickRand(outAll));
    }
    // Specifically with an involution bridge w!
    for (let t = 0; t < 200 && borelCases.length < 7; t++) {
      tryBorelCase(`B11_(5,5)+inv_${borelCases.length}`, [pickRand(borelByOrd[5]), pickRand(borelByOrd[5])], pickRand(outByOrd[2]));
    }
  } else if (q === 13) {
    // B_13 = C_13 : C_6 (ord 78): BOTH bipartite ((6,6), (6,2)) AND non-bipartite ((6,3), (13,6), (3,2))!
    // 1. Bipartite (6, 6) + involution / order-3 / order-6 bridge
    for (let t = 0; t < 300 && borelCases.length < 2; t++) {
      tryBorelCase(`B13_BIP_(6,6)+inv_${borelCases.length}`, [pickRand(borelByOrd[6]), pickRand(borelByOrd[6])], pickRand(outByOrd[2]));
    }
    // 2. Bipartite cubic fiber (6, 2) + bridge!
    for (let t = 0; t < 300 && borelCases.length < 4; t++) {
      tryBorelCase(`B13_BIP_CUBIC_(6,2)+out_${borelCases.length}`, [pickRand(borelByOrd[6]), pickRand(borelByOrd[2])], pickRand(outAll));
    }
    // 3. Non-bipartite (6, 3) + bridge
    for (let t = 0; t < 300 && borelCases.length < 6; t++) {
      tryBorelCase(`B13_NONBIP_(6,3)+inv_${borelCases.length}`, [pickRand(borelByOrd[6]), pickRand(borelByOrd[3])], pickRand(outByOrd[2]));
    }
    // 4. Non-bipartite cubic fiber (3, 2) + bridge!
    for (let t = 0; t < 300 && borelCases.length < 8; t++) {
      tryBorelCase(`B13_NONBIP_CUBIC_(3,2)+out_${borelCases.length}`, [pickRand(borelByOrd[3]), pickRand(borelByOrd[2])], pickRand(outAll));
    }
  } else if (q === 16) {
    // B_16 = C_2^4 : C_15 (ord 240, non-bipartite): generated by (2, 15) [cubic fiber!], (15, 15) [deg 4], (5, 3, 2) etc.
    for (let t = 0; t < 300 && borelCases.length < 2; t++) {
      tryBorelCase(`B16_CUBIC_(2,15)+inv_${borelCases.length}`, [pickRand(borelByOrd[2]), pickRand(borelByOrd[15])], pickRand(outByOrd[2]));
    }
    for (let t = 0; t < 300 && borelCases.length < 4; t++) {
      tryBorelCase(`B16_(15,15)+inv_${borelCases.length}`, [pickRand(borelByOrd[15]), pickRand(borelByOrd[15])], pickRand(outByOrd[2]));
    }
    for (let t = 0; t < 300 && borelCases.length < 6; t++) {
      tryBorelCase(`B16_(15,5)+out_${borelCases.length}`, [pickRand(borelByOrd[15]), pickRand(borelByOrd[5])], pickRand(outAll));
    }
  }

  // PART B: Non-Borel sparse minimal symmetric generating sets!
  const sparseCases = [];
  const allByOrd = {};
  for (let i = 1; i < G.n; i++) {
    const o = G.elemOrder[i];
    if (!allByOrd[o]) allByOrd[o] = [];
    allByOrd[o].push(i);
  }

  function trySparseCase(label, gens) {
    const S = G.symClosure(gens);
    if (!G.isMSGS(S)) return false;
    // Ensure non-Borel (specifically check S cap B_q doesn't generate B_q)
    const S_B = S.filter(s => s < G.borelOrder);
    if (G.subgroupSize(S_B) === G.borelOrder) return false;
    const sig = S.join(',');
    if (seenSig.has(sig)) return false;
    seenSig.add(sig);

    const pairs = G.atomicPairsOf(S);
    const res = findGeneralHamCycle(G, S, sparseCases.length + q * 100, q === 16 ? 120 : 250);
    const prof = res.ok ? G.borelProfile(res.cycle) : null;
    const entry = {
      label,
      rank: pairs.length,
      degree: S.length,
      orders: pairs.map(p => G.elemOrder[p[0]]),
      ok: res.ok,
      attempts: res.attempts || null,
      elapsedMs: res.elapsedMs,
      borelProfile: prof
    };
    sparseCases.push(entry);
    console.log(`  [SPARSE]     ${label} | rank=${entry.rank} deg=${entry.degree} ord=${JSON.stringify(entry.orders)} -> ok=${entry.ok} revisits=${prof?.revisitsPerCoset} avgSeg=${prof?.avgSeg} [${entry.elapsedMs}ms]`);
    return true;
  }

  // 1. Cubic rank-2 (2, 3) — classic modular-group quotient!
  for (let t = 0; t < 300 && sparseCases.length < 2; t++) {
    trySparseCase(`cubic_rank2_(2,3)_${sparseCases.length}`, [pickRand(allByOrd[2]), pickRand(allByOrd[3])]);
  }
  // 2. Cubic rank-2 (2, s) with larger s (5 or 7 or 15)
  const bigOrd = q === 11 ? 5 : q === 13 ? 7 : 5;
  for (let t = 0; t < 300 && sparseCases.length < 4; t++) {
    trySparseCase(`cubic_rank2_(2,${bigOrd})_${sparseCases.length}`, [pickRand(allByOrd[2]), pickRand(allByOrd[bigOrd])]);
  }
  // 3. 3-involution cubic (2, 2, 2)
  for (let t = 0; t < 400 && sparseCases.length < 6; t++) {
    trySparseCase(`cubic_3inv_(2,2,2)_${sparseCases.length}`, [pickRand(allByOrd[2]), pickRand(allByOrd[2]), pickRand(allByOrd[2])]);
  }
  // 4. Quartic rank-2 (3, 3) and (3, bigOrd)
  for (let t = 0; t < 300 && sparseCases.length < 8; t++) {
    trySparseCase(`quartic_rank2_(3,${bigOrd})_${sparseCases.length}`, [pickRand(allByOrd[3]), pickRand(allByOrd[bigOrd])]);
  }

  return {
    q,
    groupName: `PSL(2,${q})`,
    order: G.n,
    borelOrder: G.borelOrder,
    borelIndex: q + 1,
    twoPointStabOrder: G.k,
    borelLiftTests: borelCases,
    borelLiftSummary: {
      tested: borelCases.length,
      succeeded: borelCases.filter(c => c.ok).length,
      all1Pass: borelCases.every(c => c.ok && c.borelProfile?.is1Pass)
    },
    sparseNonBorelTests: sparseCases,
    sparseSummary: {
      tested: sparseCases.length,
      succeeded: sparseCases.filter(c => c.ok).length
    }
  };
}

function main() {
  const t0 = Date.now();
  const results = {
    generatedAt: new Date().toISOString(),
    groups: [
      runForPSL2(11),
      runForPSL2(13),
      runForPSL2(16)
    ],
    totalElapsedMs: Date.now() - t0
  };
  const outPath = path.join(__dirname, 'psl2_large_results.json');
  fs.writeFileSync(outPath, JSON.stringify(results, null, 2));
  console.log(`\nSaved large-order PSL(2,q) verification results to ${outPath} in ${results.totalElapsedMs} ms.`);
}

main();
