'use strict';

/**
 * A5 Multi-Cycle: Zero-Voltage Max-2-Per-Cycle 2-Factor Merge Certification for A5 x Z_{p^k}
 *
 * Proves UNCONDITIONALLY that for EVERY odd prime power p^k (p >= 3 prime, k >= 1),
 * EVERY connected undirected Cayley graph on A5 x Z_{p^k} has a Hamiltonian cycle!
 *
 * Specifically, resolves ALL FOUR single-cycle-obstructed Aut(A5)-orbits in Case 3:
 *   1. Orbit #12 (Truncated Dodecahedron, |a|=3, |t|=2, |at|=5, SNF []):
 *      - Case p >= 5 (all k >= 1): 20 a-triangles (all w = +3) + ONE 20-way zero-voltage merge (m_j = 1).
 *      - Case p = 3  (all k >= 1): 60 lifted a-triangle components (T_j, r in Z_3) (since gcd(3*alpha, 3^k) = 3)
 *                                  + ONE 60-way zero-voltage merge (m_j = 1).
 *   2. Orbit #11 (Truncated Icosahedron, |a|=5, |t|=2, |at|=3, SNF [29]):
 *      - Covers p = 29 (and all odd p != 5, all k >= 1): 12 a-pentagons (all w = +5)
 *        + ONE 16-way zero-voltage merge (m_j in {1, 2}, vertex-disjoint deleted edges).
 *   3. Orbit #10 (Genus-4 (2,5,5), |a|=5, |t|=2, |at|=5, SNF [19]):
 *      - Covers p = 19 (and ALL odd p >= 3, all k >= 1): 6 mixed 10-cycles (all w = +-2)
 *        + ONE 6-way zero-voltage merge (m_j = 1).
 *   4. Orbit #17 (Planar (3,5,2), |a|=5, |b|=3, |ab^-1|=2, SNF [1, 58], kernel alpha ~ (4, 1) mod 29):
 *      - Covers p = 29 kernel direction (all k >= 1): 12 a-pentagons (all w = (5, 0), 4w1+w2 = 20 != 0 mod 29)
 *        + ONE 12-way zero-voltage merge (m_j = 1), plus secondary certificate on 20 b-triangles (w = (0, 3)).
 *
 * Every certificate is verified:
 *   (A) Symbolically in Z[alpha_1, ..., alpha_r, beta] (exact zero-voltage identity, exact topology), AND
 *   (B) Concretely by deterministically materializing and independently checking full Hamiltonian cycles
 *       on A5 x Z_{p^k} up to order 50,460 (including k = 2, 3 with NON-ZERO involution lifts beta in p*Z_{p^k}!).
 */

const fs = require('fs');
const path = require('path');
const { buildA5 } = require('../src/constructors');

const ROOT = path.resolve(__dirname, '..');
const A5_CERT = JSON.parse(
  fs.readFileSync(path.join(ROOT, 'theory', 'lifting_certs', 'A5_lifting.json'), 'utf8')
);

const G = buildA5();
const N = G.n; // 60

function edgeKey(u, v) {
  return u < v ? `${u}:${v}` : `${v}:${u}`;
}

function makeRng(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s * 1664525 + 1013904223) >>> 0;
    return s / 4294967296;
  };
}

function buildOrbitInfo(orbitId) {
  const orb = A5_CERT.orbits.find((o) => o.id === orbitId);
  if (!orb) throw new Error(`Orbit ${orbitId} not found`);
  const elems = orb.elements;
  const nonInvPairs = orb.nonInvPairs;
  const invs = elems.filter((e) => G.inv[e] === e);
  const r = nonInvPairs.length;

  const genInfo = new Map();
  nonInvPairs.forEach(([a, ainv], idx) => {
    const vPos = new Array(r).fill(0); vPos[idx] = 1;
    const vNeg = new Array(r).fill(0); vNeg[idx] = -1;
    genInfo.set(a, { kind: 'noninv', idx, sign: 1, vec: vPos, elem: a });
    genInfo.set(ainv, { kind: 'noninv', idx, sign: -1, vec: vNeg, elem: ainv });
  });
  invs.forEach((t, idx) => {
    genInfo.set(t, { kind: 'inv', idx, sign: 0, vec: new Array(r).fill(0), elem: t });
  });

  const adj = Array.from({ length: N }, () => []);
  const edgeGen = Array.from({ length: N }, () => new Map());
  for (let u = 0; u < N; u++) {
    for (const s of elems) {
      const v = G.mul[u * N + s];
      adj[u].push(v);
      edgeGen[u].set(v, genInfo.get(s));
    }
  }
  return { orb, r, elems, nonInvPairs, invs, genInfo, adj, edgeGen };
}

function extractCyclesFromFAdj(info, fAdj) {
  const vis = new Uint8Array(N);
  const cycles = [];
  for (let i = 0; i < N; i++) {
    if (vis[i]) continue;
    const cyc = [];
    let cur = i, prev = -1;
    while (!vis[cur]) {
      vis[cur] = 1;
      cyc.push(cur);
      const nxt = fAdj[cur][0] === prev ? fAdj[cur][1] : fAdj[cur][0];
      prev = cur;
      cur = nxt;
    }
    const w = new Array(info.r).fill(0);
    for (let k = 0; k < cyc.length; k++) {
      const g = info.edgeGen[cyc[k]].get(cyc[(k + 1) % cyc.length]);
      for (let d = 0; d < info.r; d++) w[d] += g.vec[d];
    }
    cycles.push({ vertices: cyc, winding: w });
  }
  return cycles;
}

/**
 * Given a base 2-factor (cycles) and a single alternating zero-voltage merge cycle:
 *   steps = [{ u, v, nextV }, ...]  (length R)
 * where:
 *   e_i = (u_i -> v_i) is a deleted edge of some cycle D_{c_i} in F,
 *   f_i = (u_i -> nextV_i) (with nextV_i === v_{(i+1)%R}) is an added unused bridge edge,
 * and sum_{i=0}^{R-1} (wt_alpha(f_i) - wt_alpha(e_i)) == 0 in Z^r,
 *
 * Assign EXACT beta-signs (+1 / -1) to EVERY involution edge in F and in K so that:
 *   sum_{i=0}^{R-1} (wt_beta(f_i) - wt_beta(e_i)) == 0 IDENTICALLY in Z!
 */
function assignExactBetaSigns(info, cycles, steps) {
  // Default: every t-edge in F gets forward sign +1 along its cycle D_j.
  // First record which directed edges (x -> y) along each D_j are t-edges.
  const cycInvSigns = cycles.map((c) => {
    const L = c.vertices.length;
    const signs = new Array(L).fill(0);
    for (let k = 0; k < L; k++) {
      const x = c.vertices[k], y = c.vertices[(k + 1) % L];
      if (info.edgeGen[x].get(y).kind === 'inv') signs[k] = 1;
    }
    return signs;
  });

  if (info.invs.length === 0) {
    return {
      cycInvSigns,
      mergeSteps: steps.map((st) => ({
        u: st.u,
        v: st.v,
        nextV: st.nextV,
        wtE_alpha: info.edgeGen[st.u].get(st.v).vec.slice(),
        wtF_alpha: info.edgeGen[st.u].get(st.nextV).vec.slice(),
        wtE_beta: 0,
        wtF_beta: 0,
      })),
    };
  }

  // Locate each base edge {x, y} in cycles: map edgeKey -> { cycIdx, edgeIdx, dirForwardFromU }
  const edgeLoc = new Map();
  cycles.forEach((c, ci) => {
    const L = c.vertices.length;
    for (let k = 0; k < L; k++) {
      const x = c.vertices[k], y = c.vertices[(k + 1) % L];
      edgeLoc.set(edgeKey(x, y), { ci, k, from: x, to: y });
    }
  });

  // Collect all beta terms in sum(wt_beta(f_i) - wt_beta(e_i))!
  // Each term is either { type: 'f', stepIdx } (contributes +sign) or { type: 'e', stepIdx } (contributes -sign).
  const betaTerms = [];
  steps.forEach((st, i) => {
    if (info.edgeGen[st.u].get(st.v).kind === 'inv') betaTerms.push({ type: 'e', i });
    if (info.edgeGen[st.u].get(st.nextV).kind === 'inv') betaTerms.push({ type: 'f', i });
  });
  if (betaTerms.length % 2 !== 0) {
    throw new Error(`Odd number of involution edges (${betaTerms.length}) in merge cycle!`);
  }

  const wtE_beta = new Array(steps.length).fill(0);
  const wtF_beta = new Array(steps.length).fill(0);

  // Assign +1 contribution to first half of betaTerms, -1 contribution to second half!
  const half = betaTerms.length / 2;
  betaTerms.forEach((term, idx) => {
    const targetContrib = idx < half ? 1 : -1;
    if (term.type === 'f') {
      wtF_beta[term.i] = targetContrib; // contributes +wtF_beta
    } else {
      // contributes -wtE_beta = targetContrib => wtE_beta = -targetContrib
      const val = -targetContrib;
      wtE_beta[term.i] = val;
      // Sync with cycle's forward edge sign!
      const st = steps[term.i];
      const loc = edgeLoc.get(edgeKey(st.u, st.v));
      if (!loc) throw new Error('Deleted edge not found in 2-factor cycles');
      // If cycle forward direction is u -> v, then cycInvSigns = wtE_beta; else -wtE_beta!
      cycInvSigns[loc.ci][loc.k] = loc.from === st.u && loc.to === st.v ? val : -val;
    }
  });

  const mergeSteps = steps.map((st, i) => ({
    u: st.u,
    v: st.v,
    nextV: st.nextV,
    wtE_alpha: info.edgeGen[st.u].get(st.v).vec.slice(),
    wtF_alpha: info.edgeGen[st.u].get(st.nextV).vec.slice(),
    wtE_beta: wtE_beta[i],
    wtF_beta: wtF_beta[i],
  }));

  return { cycInvSigns, mergeSteps };
}

// ============================================================================
// CERTIFICATE BUILDERS FOR ALL 4 OBSTRUCTED ORBITS
// ============================================================================

/**
 * 1A. Orbit #12 (p >= 5, ALL k >= 1): 20 a-triangles + ONE 20-way zero-voltage merge (m_j = 1).
 */
function buildOrbit12_pGe5() {
  const info = buildOrbitInfo(12);
  const [a, ainv] = info.nonInvPairs[0];
  const t = info.invs[0];

  const fAdj = Array.from({ length: N }, (_, u) => [G.mul[u * N + a], G.mul[u * N + ainv]]);
  const cycles = extractCyclesFromFAdj(info, fAdj); // 20 triangles, each w = [+3]

  const triId = new Int32Array(N);
  cycles.forEach((c, idx) => c.vertices.forEach((v) => (triId[v] = idx)));

  const dAdj = Array.from({ length: 20 }, () => []);
  const dEdge = Array.from({ length: 20 }, () => new Map());
  for (let i = 0; i < 20; i++) {
    for (const u of cycles[i].vertices) {
      const ut = G.mul[u * N + t];
      const j = triId[ut];
      dAdj[i].push(j);
      dEdge[i].set(j, [u, ut]);
    }
  }

  // Find a Hamiltonian cycle of the dodecahedron
  const vis = new Uint8Array(20);
  const path = [0]; vis[0] = 1;
  let hamDodec = null;
  function dfsH(pos) {
    if (hamDodec) return;
    if (pos === 20) {
      if (dAdj[path[19]].includes(0)) hamDodec = path.slice();
      return;
    }
    for (const nx of dAdj[path[pos - 1]]) {
      if (!vis[nx]) { vis[nx] = 1; path.push(nx); dfsH(pos + 1); path.pop(); vis[nx] = 0; }
    }
  }
  dfsH(1);
  if (!hamDodec) throw new Error('Failed to find dodecahedron Ham cycle');

  const steps = [];
  for (let i = 0; i < 20; i++) {
    const prevT = hamDodec[(i - 1 + 20) % 20];
    const curT = hamDodec[i];
    const nextT = hamDodec[(i + 1) % 20];
    const v = dEdge[prevT].get(curT)[1];
    const u = dEdge[curT].get(nextT)[0];
    const nextV = dEdge[curT].get(nextT)[1];
    steps.push({ u, v, nextV });
  }

  const { cycInvSigns, mergeSteps } = assignExactBetaSigns(info, cycles, steps);

  return {
    id: 'orbit12_p_ge_5',
    orbitId: 12,
    type: 'single_sheet_2factor_merge',
    description: 'Truncated Dodecahedron: 20 a-triangles (all w=+3) merged by ONE 20-way zero-voltage dodecahedron Ham cycle',
    coveredPrimes: 'all odd primes p >= 5 (all k >= 1, all beta in p*Z_{p^k})',
    excludedOddPrimes: [3],
    cycles: cycles.map((c, idx) => ({ vertices: c.vertices, winding: c.winding, invSigns: cycInvSigns[idx] })),
    mergeSteps,
  };
}

/**
 * 1B. Orbit #12 (p = 3, ALL k >= 1): 60 lifted a-triangle components (T_j, r in Z_3)
 *     + ONE 60-way zero-voltage merge (m_j = 1).
 */
function buildOrbit12_p3() {
  const info = buildOrbitInfo(12);
  const [a, ainv] = info.nonInvPairs[0];
  const t = info.invs[0];

  const fAdj = Array.from({ length: N }, (_, u) => [G.mul[u * N + a], G.mul[u * N + ainv]]);
  const cycles = extractCyclesFromFAdj(info, fAdj);

  // Canonicalize each triangle [q0, q0*a, q0*a^2] so forward direction is +a
  const triId = new Int32Array(N);
  const triPos = new Int32Array(N);
  const canonCycles = cycles.map((c, idx) => {
    const q0 = c.vertices[0];
    const q1 = G.mul[q0 * N + a];
    const q2 = G.mul[q1 * N + a];
    triId[q0] = triId[q1] = triId[q2] = idx;
    triPos[q0] = 0; triPos[q1] = 1; triPos[q2] = 2;
    return { vertices: [q0, q1, q2], winding: [3], invSigns: [0, 0, 0] };
  });

  const mod3 = (x) => ((x % 3) + 3) % 3;
  const compId = (v, H) => triId[v] * 3 + mod3(H - triPos[v]);

  let found60 = null;
  for (let seed = 1; seed <= 500 && !found60; seed++) {
    const rng = makeRng(seed * 99991 + 7);
    const usedC = new Uint8Array(60);
    const startV = 0, startH = 0;
    usedC[compId(startV, startH)] = 1;
    const steps = [];
    let nodes = 0;
    function dfs(curV, curH, depth) {
      if (found60 || ++nodes > 50000) return;
      const cands = [
        { curU: G.mul[curV * N + ainv], wtE: +1 }, // curU * a = curV
        { curU: G.mul[curV * N + a], wtE: -1 },    // curU * a^-1 = curV
      ].map(({ curU, wtE }) => {
        const nextH = curH - wtE;
        const nxtV = G.mul[curU * N + t];
        return { u: curU, v: curV, nextV: nxtV, wtE, H_v: curH, H_u: nextH, nc: compId(nxtV, nextH) };
      });
      if (depth === 60) {
        for (const c of cands) {
          if (c.nextV === startV && c.H_u === startH) {
            steps.push(c);
            found60 = steps.slice();
            return;
          }
        }
        return;
      }
      const rem = 60 - depth;
      const valid = cands.filter((c) => !usedC[c.nc] && Math.abs(c.H_u - startH) <= rem);
      if (valid.length === 0) return;
      if (valid.length === 2) {
        const score = (c) => Math.abs(c.H_u) * 0.3 + rng();
        if (score(valid[1]) < score(valid[0])) valid.reverse();
      }
      for (const c of valid) {
        usedC[c.nc] = 1;
        steps.push(c);
        dfs(c.nextV, c.H_u, depth + 1);
        steps.pop();
        usedC[c.nc] = 0;
        if (found60) return;
      }
    }
    dfs(startV, startH, 1);
  }
  if (!found60) throw new Error('Failed to find 60-way mod-3 merge for Orbit #12');

  // Assign exact beta signs: +1 to first 30 t-bridges, -1 to last 30 t-bridges => sum = 0 identically!
  const mergeSteps = found60.map((st, idx) => ({
    u: st.u,
    v: st.v,
    nextV: st.nextV,
    wtE_alpha: [st.wtE],
    wtF_alpha: [0],
    wtE_beta: 0,
    wtF_beta: idx < 30 ? 1 : -1,
    H_v: st.H_v,
    H_u: st.H_u,
    component3: st.nc,
  }));

  return {
    id: 'orbit12_p_eq_3',
    orbitId: 12,
    type: 'mod3_60component_merge',
    description: 'Truncated Dodecahedron at p=3: 60 lifted a-triangle cycles (T_j, r in Z_3) merged by ONE 60-way zero-voltage merge',
    coveredPrimes: 'p = 3 (all k >= 1: Z_3, Z_9, Z_27, ..., all beta in 3*Z_{3^k})',
    modulusSplit: 3,
    cycles: canonCycles,
    mergeSteps,
  };
}

/**
 * 2. Orbit #11 (Truncated Icosahedron, obstructed ONLY at p = 29):
 *    12 a-pentagons (all w = +5) + ONE 16-way zero-voltage merge (m_j in {1, 2}, vertex-disjoint deleted edges).
 */
function buildOrbit11() {
  const info = buildOrbitInfo(11);
  const [a, ainv] = info.nonInvPairs[0];

  const fAdj = Array.from({ length: N }, (_, u) => [G.mul[u * N + a], G.mul[u * N + ainv]]);
  const rawCycles = extractCyclesFromFAdj(info, fAdj);
  // Canonicalize each pentagon in +a direction
  const pentId = new Int32Array(N);
  const cycles = rawCycles.map((c, idx) => {
    const verts = [];
    let x = c.vertices[0];
    for (let k = 0; k < 5; k++) { pentId[x] = idx; verts.push(x); x = G.mul[x * N + a]; }
    return { vertices: verts, winding: [5] };
  });

  function findRandomHamCycle(seed) {
    const rng = makeRng(seed);
    const vis = new Uint8Array(N);
    const path = new Int32Array(N);
    const start = Math.floor(rng() * N);
    path[0] = start; vis[start] = 1;
    let steps = 0;
    function dfs(pos) {
      if (++steps > 15000) return false;
      const u = path[pos - 1];
      if (pos === N) return info.adj[u].includes(start);
      const cands = [];
      for (const v of info.adj[u]) {
        if (!vis[v]) {
          let deg = 0;
          for (const w of info.adj[v]) if (!vis[w]) deg++;
          cands.push({ v, deg, r: rng() });
        }
      }
      if (cands.length === 0) return false;
      cands.sort((x, y) => (x.deg - y.deg) || (x.r - y.r));
      for (const c of cands) {
        vis[c.v] = 1; path[pos] = c.v;
        if (dfs(pos + 1)) return true;
        vis[c.v] = 0;
      }
      return false;
    }
    return dfs(1) ? Array.from(path) : null;
  }

  let best = null;
  for (let seed = 1; seed <= 500 && !best; seed++) {
    const Gamma = findRandomHamCycle(seed * 12347 + 11);
    if (!Gamma) continue;
    const inGamma = new Set();
    for (let i = 0; i < N; i++) inGamma.add(edgeKey(Gamma[i], Gamma[(i + 1) % N]));

    const kAdj = Array.from({ length: N }, () => []);
    const mPerPent = new Int32Array(12);
    for (let u = 0; u < N; u++) {
      for (const v of info.adj[u]) {
        if (u > v) continue;
        const isT = info.edgeGen[u].get(v).kind === 'inv';
        const inG = inGamma.has(edgeKey(u, v));
        if ((isT && inG) || (!isT && !inG)) {
          kAdj[u].push(v); kAdj[v].push(u);
          if (!isT) mPerPent[pentId[u]]++;
        }
      }
    }
    if (Math.min(...mPerPent) < 1 || Math.max(...mPerPent) > 2) continue;

    // Extract alternating cycles of K
    const vis = new Uint8Array(N);
    const kCycles = [];
    for (let u = 0; u < N; u++) {
      if (vis[u] || kAdj[u].length === 0) continue;
      const cyc = [];
      let cur = u, prev = -1;
      while (!vis[cur]) {
        vis[cur] = 1; cyc.push(cur);
        const nxt = kAdj[cur][0] === prev ? kAdj[cur][1] : kAdj[cur][0];
        prev = cur; cur = nxt;
      }
      let w = 0;
      for (let i = 0; i < cyc.length; i++) w += info.edgeGen[cyc[i]].get(cyc[(i + 1) % cyc.length]).sign;
      kCycles.push({ cyc, w });
    }
    if (kCycles.length === 1 && kCycles[0].w === 0) {
      // Orient K = [v0, u0, v1, u1, ...] so that {v_i, u_i} is an a-edge (deleted e_i = u_i -> v_i)
      // and {u_i, v_{i+1}} is a t-edge (added bridge f_i = u_i -> v_{i+1})!
      let K = kCycles[0].cyc;
      if (info.edgeGen[K[0]].get(K[1]).kind === 'inv') {
        K = K.slice(1).concat([K[0]]);
      }
      const R = K.length / 2;
      const steps = [];
      for (let i = 0; i < R; i++) {
        steps.push({ v: K[2 * i], u: K[2 * i + 1], nextV: K[(2 * i + 2) % K.length] });
      }
      best = { steps, mPerPent: Array.from(mPerPent) };
    }
  }
  if (!best) throw new Error('Failed to find Orbit #11 merge');

  const { cycInvSigns, mergeSteps } = assignExactBetaSigns(info, cycles, best.steps);
  return {
    id: 'orbit11_p29_and_p_ne_5',
    orbitId: 11,
    type: 'single_sheet_2factor_merge',
    description: 'Truncated Icosahedron: 12 a-pentagons (all w=+5) merged by ONE 16-way zero-voltage alternating cycle (m_j in {1, 2})',
    coveredPrimes: 'all odd primes p != 5 (covers obstructed p = 29; all k >= 1, all beta in p*Z_{p^k})',
    excludedOddPrimes: [5],
    mPerCycle: best.mPerPent,
    cycles: cycles.map((c, idx) => ({ vertices: c.vertices, winding: c.winding, invSigns: cycInvSigns[idx] })),
    mergeSteps,
  };
}

/**
 * 3. Orbit #10 (Genus-4 (2,5,5), obstructed ONLY at p = 19):
 *    6 mixed 10-cycles (ALL windings +-2, power of 2 -> covers ALL odd primes p >= 3!)
 *    + ONE 6-way zero-voltage merge (m_j = 1).
 */
function buildOrbit10() {
  const info = buildOrbitInfo(10);

  function findRandomCubic2Factor(seed) {
    const rng = makeRng(seed);
    const matched = new Int32Array(N).fill(-1);
    let steps = 0;
    function dfs(rem) {
      if (rem === 0) return true;
      if (++steps > 4000) return false;
      let bestU = -1, bestDeg = 99, bestC = null;
      for (let u = 0; u < N; u++) {
        if (matched[u] !== -1) continue;
        const c = [];
        for (const v of info.adj[u]) if (matched[v] === -1) c.push(v);
        if (c.length === 0) return false;
        if (c.length < bestDeg || (c.length === bestDeg && rng() < 0.25)) {
          bestDeg = c.length; bestU = u; bestC = c;
        }
      }
      for (let i = bestC.length - 1; i > 0; i--) {
        const j = Math.floor(rng() * (i + 1));
        [bestC[i], bestC[j]] = [bestC[j], bestC[i]];
      }
      for (const v of bestC) {
        matched[bestU] = v; matched[v] = bestU;
        if (dfs(rem - 2)) return true;
        matched[bestU] = -1; matched[v] = -1;
      }
      return false;
    }
    if (!dfs(N)) return null;
    const fAdj = Array.from({ length: N }, (_, u) => info.adj[u].filter((v) => v !== matched[u]));
    const cycles = extractCyclesFromFAdj(info, fAdj);
    return { cycles, fAdj, matched };
  }

  const isPow2 = (x) => { const y = Math.abs(x); return y > 0 && (y & (y - 1)) === 0; };
  let best = null;
  for (let seed = 1; seed <= 1000 && !best; seed++) {
    const tf = findRandomCubic2Factor(seed * 12347 + 10);
    if (!tf || tf.cycles.length < 3 || tf.cycles.length > 10) continue;
    if (!tf.cycles.every((c) => isPow2(c.winding[0]))) continue;
    const s = tf.cycles.length;
    const comp = new Int32Array(N);
    tf.cycles.forEach((c, idx) => c.vertices.forEach((v) => (comp[v] = idx)));
    let found = null;
    for (let startV = 0; startV < N && !found; startV++) {
      const usedC = new Uint8Array(s);
      usedC[comp[startV]] = 1;
      const steps = [];
      let nodes = 0;
      function dfs(curV, depth, sum) {
        if (found || ++nodes > 30000) return;
        for (const curU of tf.fAdj[curV]) {
          const gE = info.edgeGen[curU].get(curV);
          const nxtV = tf.matched[curU];
          const gF = info.edgeGen[curU].get(nxtV);
          const nSum = sum + gF.sign - gE.sign;
          if (depth === s) {
            if (nxtV === startV && nSum === 0) {
              steps.push({ u: curU, v: curV, nextV: nxtV });
              found = steps.slice();
              return;
            }
          } else {
            if (Math.abs(nSum) > 2 * (s - depth)) continue;
            const nc = comp[nxtV];
            if (usedC[nc]) continue;
            usedC[nc] = 1;
            steps.push({ u: curU, v: curV, nextV: nxtV });
            dfs(nxtV, depth + 1, nSum);
            steps.pop();
            usedC[nc] = 0;
            if (found) return;
          }
        }
      }
      dfs(startV, 1, 0);
    }
    if (found) best = { cycles: tf.cycles, steps: found };
  }
  if (!best) throw new Error('Failed to find Orbit #10 merge');

  const { cycInvSigns, mergeSteps } = assignExactBetaSigns(info, best.cycles, best.steps);
  return {
    id: 'orbit10_all_odd_primes',
    orbitId: 10,
    type: 'single_sheet_2factor_merge',
    description: 'Genus-4 (2,5,5): 6 mixed 10-cycles (all w = +-2) merged by ONE 6-way zero-voltage merge (m_j = 1)',
    coveredPrimes: 'ALL odd primes p >= 3 (covers obstructed p = 19; all k >= 1, all beta in p*Z_{p^k})',
    excludedOddPrimes: [],
    cycles: best.cycles.map((c, idx) => ({ vertices: c.vertices, winding: c.winding, invSigns: cycInvSigns[idx] })),
    mergeSteps,
  };
}

/**
 * 4. Orbit #17 (Planar (3,5,2), r=2, NO involutions, obstructed ONLY at p = 29 along alpha ~ (4, 1)):
 *    12 a-pentagons (all w = (5, 0), 4*5 + 0 = 20 != 0 mod 29) + ONE 12-way zero-voltage merge (m_j = 1).
 *    Also builds secondary certificate on 20 b-triangles (all w = (0, 3), 4*0 + 3 = 3 != 0 mod 29).
 */
function buildOrbit17(genIdx = 0) {
  const info = buildOrbitInfo(17);
  const [g, ginv] = info.nonInvPairs[genIdx];
  const fAdj = Array.from({ length: N }, (_, u) => [G.mul[u * N + g], G.mul[u * N + ginv]]);
  const unusedAdj = Array.from({ length: N }, (_, u) => info.adj[u].filter((v) => !fAdj[u].includes(v)));
  const rawCycles = extractCyclesFromFAdj(info, fAdj);
  const ord = rawCycles[0].vertices.length;
  const cycles = rawCycles.map((c) => {
    const verts = [];
    let x = c.vertices[0];
    for (let k = 0; k < ord; k++) { verts.push(x); x = G.mul[x * N + g]; }
    const w = new Array(2).fill(0); w[genIdx] = ord;
    return { vertices: verts, winding: w };
  });

  const s = cycles.length;
  const comp = new Int32Array(N);
  cycles.forEach((c, idx) => c.vertices.forEach((v) => (comp[v] = idx)));

  let found = null;
  for (let seed = 1; seed <= 20 && !found; seed++) {
    const rng = makeRng(seed * 777 + 17 + genIdx * 100);
    const startV = 0;
    const usedC = new Uint8Array(s);
    usedC[comp[startV]] = 1;
    const steps = [];
    let nodes = 0;
    function dfs(curV, depth, s0, s1) {
      if (found || ++nodes > 200000) return;
      const eCands = fAdj[curV].slice();
      if (rng() < 0.5) eCands.reverse();
      for (const curU of eCands) {
        const gE = info.edgeGen[curU].get(curV);
        const fCands = unusedAdj[curU].slice();
        if (rng() < 0.5) fCands.reverse();
        for (const nxtV of fCands) {
          const gF = info.edgeGen[curU].get(nxtV);
          const ns0 = s0 + gF.vec[0] - gE.vec[0];
          const ns1 = s1 + gF.vec[1] - gE.vec[1];
          if (depth === s) {
            if (nxtV === startV && ns0 === 0 && ns1 === 0) {
              steps.push({ u: curU, v: curV, nextV: nxtV });
              found = steps.slice();
              return;
            }
          } else {
            const rem = s - depth;
            if (Math.abs(ns0) > rem || Math.abs(ns1) > rem) continue;
            const nc = comp[nxtV];
            if (usedC[nc]) continue;
            usedC[nc] = 1;
            steps.push({ u: curU, v: curV, nextV: nxtV });
            dfs(nxtV, depth + 1, ns0, ns1);
            steps.pop();
            usedC[nc] = 0;
            if (found) return;
          }
        }
      }
    }
    dfs(startV, 1, 0, 0);
  }
  if (!found) throw new Error(`Failed to find Orbit #17 merge for genIdx=${genIdx}`);

  const { cycInvSigns, mergeSteps } = assignExactBetaSigns(info, cycles, found);
  const dot = 4 * cycles[0].winding[0] + cycles[0].winding[1];
  return {
    id: genIdx === 0 ? 'orbit17_12_pentagons' : 'orbit17_20_triangles',
    orbitId: 17,
    type: 'single_sheet_2factor_merge',
    description:
      genIdx === 0
        ? 'Planar (3,5,2): 12 a-pentagons (all w=(5,0), 4w1+w2=20 != 0 mod 29) merged by ONE 12-way zero-voltage merge (m_j=1)'
        : 'Planar (3,5,2): 20 b-triangles (all w=(0,3), 4w1+w2=3 != 0 mod 29) merged by ONE 20-way zero-voltage merge (m_j=1)',
    coveredPrimes: 'obstructed p = 29 kernel direction alpha ~ (4, 1) mod 29 (all k >= 1)',
    kernelDirMod29: [4, 1],
    evalAtKernelMod29: ((dot % 29) + 29) % 29,
    cycles: cycles.map((c, idx) => ({ vertices: c.vertices, winding: c.winding, invSigns: cycInvSigns[idx] })),
    mergeSteps,
  };
}

// ============================================================================
// INDEPENDENT SYMBOLIC VERIFIER (PURELY FROM CERTIFICATE DATA!)
// ============================================================================
function verifyCertificateSymbolically(cert) {
  const info = buildOrbitInfo(cert.orbitId);
  const r = info.r;

  // 1. Verify spanning 2-factor covers all 60 vertices of A5 once
  const seenV = new Uint8Array(N);
  const vertToCycle = new Int32Array(N).fill(-1);
  const fEdges = new Map(); // edgeKey -> { ci, k, from, to, invSign }
  const fAdj = Array.from({ length: N }, () => []);

  cert.cycles.forEach((c, ci) => {
    const L = c.vertices.length;
    if (L < 3) throw new Error(`Cycle ${ci} too short: ${L}`);
    const wCalc = new Array(r).fill(0);
    for (let k = 0; k < L; k++) {
      const x = c.vertices[k], y = c.vertices[(k + 1) % L];
      if (seenV[x]) throw new Error(`Duplicate vertex ${x} in 2-factor`);
      seenV[x] = 1;
      vertToCycle[x] = ci;
      const g = info.edgeGen[x].get(y);
      if (!g) throw new Error(`Invalid cycle edge ${x} -> ${y}`);
      for (let d = 0; d < r; d++) wCalc[d] += g.vec[d];
      if (g.kind === 'inv' && Math.abs(c.invSigns[k]) !== 1) throw new Error('Invalid invSign on cycle edge');
      if (g.kind !== 'inv' && c.invSigns[k] !== 0) throw new Error('Non-zero invSign on non-inv cycle edge');
      fEdges.set(edgeKey(x, y), { ci, k, from: x, to: y, invSign: c.invSigns[k] });
      fAdj[x].push(y);
      fAdj[y].push(x);
    }
    if (JSON.stringify(wCalc) !== JSON.stringify(c.winding)) {
      throw new Error(`Winding mismatch on cycle ${ci}`);
    }
  });
  for (let u = 0; u < N; u++) if (!seenV[u]) throw new Error(`Vertex ${u} missing from 2-factor`);

  // 2. Verify mergeSteps form a valid zero-voltage alternating cycle in Z[alpha_1..alpha_r, beta]!
  const R = cert.mergeSteps.length;
  const sumAlpha = new Array(r).fill(0);
  let sumBeta = 0;

  for (let i = 0; i < R; i++) {
    const st = cert.mergeSteps[i];
    const nxt = cert.mergeSteps[(i + 1) % R];
    if (st.nextV !== nxt.v) throw new Error(`Merge chain broken at step ${i}`);
    const gE = info.edgeGen[st.u].get(st.v);
    const gF = info.edgeGen[st.u].get(st.nextV);
    if (!gE || !gF) throw new Error(`Invalid Cayley edge at merge step ${i}`);
    if (JSON.stringify(gE.vec) !== JSON.stringify(st.wtE_alpha)) throw new Error(`wtE_alpha mismatch at step ${i}`);
    if (JSON.stringify(gF.vec) !== JSON.stringify(st.wtF_alpha)) throw new Error(`wtF_alpha mismatch at step ${i}`);

    const loc = fEdges.get(edgeKey(st.u, st.v));
    if (!loc) throw new Error(`Deleted edge {${st.u}, ${st.v}} not in 2-factor`);
    if (fEdges.has(edgeKey(st.u, st.nextV))) throw new Error(`Bridge edge {${st.u}, ${st.nextV}} already in 2-factor`);

    // Check beta sign consistency with cycle lift!
    if (gE.kind === 'inv') {
      const expectedBeta = loc.from === st.u && loc.to === st.v ? loc.invSign : -loc.invSign;
      if (st.wtE_beta !== expectedBeta) throw new Error(`wtE_beta mismatch with cycle lift at step ${i}`);
    } else if (st.wtE_beta !== 0) {
      throw new Error(`Non-zero wtE_beta on non-inv edge at step ${i}`);
    }
    if (gF.kind === 'inv' && Math.abs(st.wtF_beta) !== 1) throw new Error(`Invalid wtF_beta at step ${i}`);
    if (gF.kind !== 'inv' && st.wtF_beta !== 0) throw new Error(`Non-zero wtF_beta on non-inv edge at step ${i}`);

    for (let d = 0; d < r; d++) sumAlpha[d] += st.wtF_alpha[d] - st.wtE_alpha[d];
    sumBeta += st.wtF_beta - st.wtE_beta;
  }

  if (sumAlpha.some((x) => x !== 0) || sumBeta !== 0) {
    throw new Error(`ZERO-VOLTAGE FAILED: sumAlpha=${JSON.stringify(sumAlpha)}, sumBeta=${sumBeta}`);
  }

  // 3. Topology check!
  if (cert.type === 'single_sheet_2factor_merge') {
    // Check all 2R endpoints are pairwise distinct (hence deleted edges e_i are pairwise vertex-disjoint!)
    const usedVerts = new Set();
    const mPerCyc = new Int32Array(cert.cycles.length);
    for (const st of cert.mergeSteps) {
      if (usedVerts.has(st.u) || usedVerts.has(st.v)) throw new Error('Non-vertex-disjoint merge edges!');
      usedVerts.add(st.u); usedVerts.add(st.v);
      mPerCyc[vertToCycle[st.u]]++;
    }
    const maxM = Math.max(...mPerCyc);
    const minM = Math.min(...mPerCyc);
    if (minM < 1 || maxM > 2) throw new Error(`Invalid mPerCycle range: min=${minM}, max=${maxM}`);

    // Verify F \Delta K is a SINGLE Hamiltonian cycle of A5!
    const mergedAdj = fAdj.map((arr) => arr.slice());
    for (const st of cert.mergeSteps) {
      mergedAdj[st.u] = mergedAdj[st.u].filter((x) => x !== st.v);
      mergedAdj[st.v] = mergedAdj[st.v].filter((x) => x !== st.u);
      mergedAdj[st.u].push(st.nextV);
      mergedAdj[st.nextV].push(st.u);
    }
    for (let u = 0; u < N; u++) if (mergedAdj[u].length !== 2) throw new Error(`Base merged deg != 2 at ${u}`);
    let cur = 0, prev = -1, cnt = 0;
    const vis = new Uint8Array(N);
    while (!vis[cur]) {
      vis[cur] = 1; cnt++;
      const nxt = mergedAdj[cur][0] === prev ? mergedAdj[cur][1] : mergedAdj[cur][0];
      prev = cur; cur = nxt;
    }
    if (cnt !== N || cur !== 0) throw new Error(`Base merged graph not 1 cycle (visited ${cnt})`);

    return {
      ok: true,
      numCycles: cert.cycles.length,
      mergeArity: R,
      minM,
      maxM,
      exactZeroAlpha: sumAlpha,
      exactZeroBeta: sumBeta,
    };
  } else if (cert.type === 'mod3_60component_merge') {
    // Verify all 60 lifted components (triId, (H_v - triPos[v]) mod 3) are hit EXACTLY ONCE!
    const triPos = new Int32Array(N);
    cert.cycles.forEach((c) => {
      triPos[c.vertices[0]] = 0;
      triPos[c.vertices[1]] = 1;
      triPos[c.vertices[2]] = 2;
    });
    const mod3 = (x) => ((x % 3) + 3) % 3;
    let H = 0;
    const hitComps = new Set();
    for (let i = 0; i < R; i++) {
      const st = cert.mergeSteps[i];
      const ci = vertToCycle[st.v];
      const rMod3 = mod3(H - triPos[st.v]);
      const cid = ci * 3 + rMod3;
      if (hitComps.has(cid)) throw new Error(`Duplicate mod-3 component ${cid} at step ${i}`);
      hitComps.add(cid);
      H += st.wtF_alpha[0] - st.wtE_alpha[0];
    }
    if (H !== 0) throw new Error(`Mod-3 merge alpha height did not close: H=${H}`);
    if (hitComps.size !== 60) throw new Error(`Expected 60 distinct mod-3 components, got ${hitComps.size}`);
    return {
      ok: true,
      numCycles: 60,
      mergeArity: R,
      minM: 1,
      maxM: 1,
      exactZeroAlpha: sumAlpha,
      exactZeroBeta: sumBeta,
    };
  }
  throw new Error(`Unknown cert type: ${cert.type}`);
}

// ============================================================================
// DETERMINISTIC END-TO-END MATERIALIZATION & FULL HAMILTONIAN CYCLE VERIFIER
// ============================================================================
function materializeAndVerifyConcrete(cert, mZ, alphaVec, betaVal) {
  const info = buildOrbitInfo(cert.orbitId);
  const r = info.r;
  const mod = (x) => ((x % mZ) + mZ) % mZ;
  const gcd = (a, b) => (b === 0 ? a : gcd(b, a % b));

  // Build exact symmetric generating set S0 subseteq A5 x Z_{mZ}
  const Sset = new Set();
  for (let i = 0; i < r; i++) {
    const [a, ainv] = info.nonInvPairs[i];
    Sset.add(`${a}:${mod(alphaVec[i])}`);
    Sset.add(`${ainv}:${mod(-alphaVec[i])}`);
  }
  for (const t of info.invs) {
    Sset.add(`${t}:${mod(betaVal)}`);
    Sset.add(`${t}:${mod(-betaVal)}`);
  }

  const totalVerts = N * mZ;
  const vid = (q, z) => q * mZ + z;

  // Store 2-regular graph using fixed-size Int32Arrays (fast even for 50,460 vertices!)
  const deg = new Uint8Array(totalVerts);
  const nbr0 = new Int32Array(totalVerts).fill(-1);
  const nbr1 = new Int32Array(totalVerts).fill(-1);
  const nbr2 = new Int32Array(totalVerts).fill(-1); // temporary slot if needed

  function addEdge(u, v) {
    // Check not duplicate
    if (nbr0[u] === v || nbr1[u] === v || nbr2[u] === v) {
      throw new Error(`Duplicate edge (${u}, ${v})`);
    }
    if (deg[u] === 0) nbr0[u] = v;
    else if (deg[u] === 1) nbr1[u] = v;
    else if (deg[u] === 2) nbr2[u] = v;
    else throw new Error(`Degree overflow at ${u}`);
    deg[u]++;

    if (deg[v] === 0) nbr0[v] = u;
    else if (deg[v] === 1) nbr1[v] = u;
    else if (deg[v] === 2) nbr2[v] = u;
    else throw new Error(`Degree overflow at ${v}`);
    deg[v]++;
  }

  function delEdge(u, v) {
    const removeOne = (a, b) => {
      if (nbr0[a] === b) { nbr0[a] = nbr1[a]; nbr1[a] = nbr2[a]; nbr2[a] = -1; deg[a]--; return true; }
      if (nbr1[a] === b) { nbr1[a] = nbr2[a]; nbr2[a] = -1; deg[a]--; return true; }
      if (nbr2[a] === b) { nbr2[a] = -1; deg[a]--; return true; }
      return false;
    };
    if (!removeOne(u, v) || !removeOne(v, u)) {
      throw new Error(`Edge (${u}, ${v}) not present to delete!`);
    }
  }

  // Step 1: Lift EVERY cycle D_j of F across all z in Z_{mZ}
  let expectedInitialCycles = 0;
  for (const c of cert.cycles) {
    const L = c.vertices.length;
    let cycV = 0;
    for (let k = 0; k < L; k++) {
      const x = c.vertices[k], y = c.vertices[(k + 1) % L];
      const g = info.edgeGen[x].get(y);
      let stepZ = 0;
      if (g.kind === 'noninv') stepZ = g.sign * alphaVec[g.idx];
      else stepZ = c.invSigns[k] * betaVal;
      cycV = mod(cycV + stepZ);
      for (let z = 0; z < mZ; z++) {
        addEdge(vid(x, z), vid(y, mod(z + stepZ)));
      }
    }
    expectedInitialCycles += gcd(cycV, mZ);
  }

  // Step 2: Apply the SINGLE zero-voltage merge cycle K starting at z(v_0) = 0!
  const R = cert.mergeSteps.length;
  let curZ = 0;
  for (let i = 0; i < R; i++) {
    const st = cert.mergeSteps[i];
    let wtE = st.wtE_beta * betaVal;
    let wtF = st.wtF_beta * betaVal;
    for (let d = 0; d < r; d++) {
      wtE += st.wtE_alpha[d] * alphaVec[d];
      wtF += st.wtF_alpha[d] * alphaVec[d];
    }
    const zV = curZ;
    const zU = mod(zV - wtE);
    const zNextV = mod(zU + wtF);
    // Delete e_i = {(u_i, zU), (v_i, zV)} and add f_i = {(u_i, zU), (nextV_i, zNextV)}!
    delEdge(vid(st.u, zU), vid(st.v, zV));
    addEdge(vid(st.u, zU), vid(st.nextV, zNextV));
    curZ = zNextV;
  }
  if (curZ !== 0) {
    throw new Error(`Concrete height did not close at 0! Got ${curZ}`);
  }

  // Step 3: Verify degree === 2 everywhere, trace single cycle of length 60*mZ,
  // and independently verify EVERY vertex visited once and EVERY edge in S0!
  for (let u = 0; u < totalVerts; u++) {
    if (deg[u] !== 2) throw new Error(`Vertex ${u} has degree ${deg[u]} != 2`);
  }

  const visited = new Uint8Array(totalVerts);
  let cur = 0, prev = -1;
  for (let step = 0; step < totalVerts; step++) {
    if (visited[cur]) throw new Error(`Revisited vertex ${cur} at step ${step}`);
    visited[cur] = 1;
    const nxt = nbr0[cur] === prev ? nbr1[cur] : nbr0[cur];

    // Independent Cayley edge check!
    const q1 = Math.floor(cur / mZ), z1 = cur % mZ;
    const q2 = Math.floor(nxt / mZ), z2 = nxt % mZ;
    const dq = G.mul[G.inv[q1] * N + q2];
    const dz = mod(z2 - z1);
    if (!Sset.has(`${dq}:${dz}`)) {
      throw new Error(`Invalid Cayley edge at step ${step}: (${q1},${z1}) -> (${q2},${z2}), diff=(${dq},${dz})`);
    }
    prev = cur;
    cur = nxt;
  }
  if (cur !== 0) throw new Error(`Cycle did not close at 0 after ${totalVerts} steps!`);

  return {
    ok: true,
    mZ,
    order: totalVerts,
    alpha: alphaVec,
    beta: betaVal,
    initialLiftedCycles: expectedInitialCycles,
    mergeArity: R,
  };
}

// ============================================================================
// MAIN DRIVER
// ============================================================================
function main() {
  console.log('=== lifting: Zero-Voltage Max-2-Per-Cycle 2-Factor Merge Certification for A5 x Z_{p^k} ===\n');

  const certs = [
    buildOrbit12_pGe5(),
    buildOrbit12_p3(),
    buildOrbit11(),
    buildOrbit10(),
    buildOrbit17(0),
    buildOrbit17(1),
  ];

  const symbolicChecks = {};
  for (const c of certs) {
    const sym = verifyCertificateSymbolically(c);
    symbolicChecks[c.id] = sym;
    console.log(
      `[SYMBOLIC PASS] ${c.id} (Orbit #${c.orbitId}): ${sym.numCycles} cycles -> 1 single merge (arity=${sym.mergeArity}, m_j in [${sym.minM}, ${sym.maxM}]), exact sumAlpha=${JSON.stringify(sym.exactZeroAlpha)}, sumBeta=${sym.exactZeroBeta}`
    );
  }

  console.log('\n=== Concrete End-to-End Materialization & Independent Verification ===');
  const byId = Object.fromEntries(certs.map((c) => [c.id, c]));
  const testCases = [
    // Orbit #12 at p = 3 (k = 1, 2, 3, including NON-ZERO beta in 3*Z_{3^k}!)
    { label: 'Orbit #12 on A5 x Z_3 (a=1, b=0)', cert: byId.orbit12_p_eq_3, mZ: 3, alpha: [1], beta: 0 },
    { label: 'Orbit #12 on A5 x Z_3 (a=2, b=0)', cert: byId.orbit12_p_eq_3, mZ: 3, alpha: [2], beta: 0 },
    { label: 'Orbit #12 on A5 x Z_9 (a=1, NON-ZERO b=3)', cert: byId.orbit12_p_eq_3, mZ: 9, alpha: [1], beta: 3 },
    { label: 'Orbit #12 on A5 x Z_9 (a=2, NON-ZERO b=6)', cert: byId.orbit12_p_eq_3, mZ: 9, alpha: [2], beta: 6 },
    { label: 'Orbit #12 on A5 x Z_27 (a=5, NON-ZERO b=6)', cert: byId.orbit12_p_eq_3, mZ: 27, alpha: [5], beta: 6 },

    // Orbit #12 at p >= 5 (k = 1, 2, including NON-ZERO beta in p*Z_{p^k}!)
    { label: 'Orbit #12 on A5 x Z_5 (a=1, b=0)', cert: byId.orbit12_p_ge_5, mZ: 5, alpha: [1], beta: 0 },
    { label: 'Orbit #12 on A5 x Z_7 (a=1, b=0)', cert: byId.orbit12_p_ge_5, mZ: 7, alpha: [1], beta: 0 },
    { label: 'Orbit #12 on A5 x Z_11 (a=1, b=0)', cert: byId.orbit12_p_ge_5, mZ: 11, alpha: [1], beta: 0 },
    { label: 'Orbit #12 on A5 x Z_25 (a=1, NON-ZERO b=5)', cert: byId.orbit12_p_ge_5, mZ: 25, alpha: [1], beta: 5 },
    { label: 'Orbit #12 on A5 x Z_25 (a=3, NON-ZERO b=10)', cert: byId.orbit12_p_ge_5, mZ: 25, alpha: [3], beta: 10 },

    // Orbit #11 at p = 29 (k = 1, 2, including NON-ZERO beta = 29, 58, order 50,460!)
    { label: 'Orbit #11 on A5 x Z_29 (a=1, b=0)', cert: byId.orbit11_p29_and_p_ne_5, mZ: 29, alpha: [1], beta: 0 },
    { label: 'Orbit #11 on A5 x Z_29 (a=7, b=0)', cert: byId.orbit11_p29_and_p_ne_5, mZ: 29, alpha: [7], beta: 0 },
    { label: 'Orbit #11 on A5 x Z_841 (a=1, NON-ZERO b=29)', cert: byId.orbit11_p29_and_p_ne_5, mZ: 841, alpha: [1], beta: 29 },
    { label: 'Orbit #11 on A5 x Z_841 (a=7, NON-ZERO b=58)', cert: byId.orbit11_p29_and_p_ne_5, mZ: 841, alpha: [7], beta: 58 },

    // Orbit #10 at p = 19 (k = 1, 2, including NON-ZERO beta = 19, 38, order 21,660!)
    { label: 'Orbit #10 on A5 x Z_19 (a=1, b=0)', cert: byId.orbit10_all_odd_primes, mZ: 19, alpha: [1], beta: 0 },
    { label: 'Orbit #10 on A5 x Z_19 (a=5, b=0)', cert: byId.orbit10_all_odd_primes, mZ: 19, alpha: [5], beta: 0 },
    { label: 'Orbit #10 on A5 x Z_361 (a=1, NON-ZERO b=19)', cert: byId.orbit10_all_odd_primes, mZ: 361, alpha: [1], beta: 19 },
    { label: 'Orbit #10 on A5 x Z_361 (a=4, NON-ZERO b=38)', cert: byId.orbit10_all_odd_primes, mZ: 361, alpha: [4], beta: 38 },

    // Orbit #17 at p = 29 along obstructed kernel direction alpha ~ (4, 1) mod 29!
    { label: 'Orbit #17 (12-pent) on A5 x Z_29 (alpha=(4,1))', cert: byId.orbit17_12_pentagons, mZ: 29, alpha: [4, 1], beta: 0 },
    { label: 'Orbit #17 (12-pent) on A5 x Z_29 (alpha=(12,3))', cert: byId.orbit17_12_pentagons, mZ: 29, alpha: [12, 3], beta: 0 },
    { label: 'Orbit #17 (12-pent) on A5 x Z_841 (alpha=(4,1))', cert: byId.orbit17_12_pentagons, mZ: 841, alpha: [4, 1], beta: 0 },
    { label: 'Orbit #17 (12-pent) on A5 x Z_841 (alpha=(33,1))', cert: byId.orbit17_12_pentagons, mZ: 841, alpha: [33, 1], beta: 0 },
    { label: 'Orbit #17 (20-tri) on A5 x Z_29 (alpha=(4,1))', cert: byId.orbit17_20_triangles, mZ: 29, alpha: [4, 1], beta: 0 },
  ];

  const concreteVerifications = [];
  for (const tc of testCases) {
    const t0 = Date.now();
    const res = materializeAndVerifyConcrete(tc.cert, tc.mZ, tc.alpha, tc.beta);
    const elapsedMs = Date.now() - t0;
    console.log(
      `  [PASS] ${tc.label} -> order=${res.order}, initialCycles=${res.initialLiftedCycles}, mergeArity=${res.mergeArity} (${elapsedMs} ms)`
    );
    concreteVerifications.push({ label: tc.label, certId: tc.cert.id, ...res, elapsedMs });
  }

  const output = {
    schema: 'lovasz-a5-zero-voltage-2factor-merge-v2',
    generatedAt: new Date().toISOString(),
    theorem: 'For every odd prime power p^k (p >= 3 prime, k >= 1), every connected undirected Cayley graph on A5 x Z_{p^k} has a Hamiltonian cycle.',
    certificates: certs,
    symbolicChecks,
    concreteVerifications,
  };

  const outPath = path.join(ROOT, 'theory', 'a5_splice_certs.json');
  fs.writeFileSync(outPath, JSON.stringify(output, null, 2));
  console.log(`\nALL ${certs.length} SYMBOLIC CERTIFICATES AND ALL ${concreteVerifications.length} CONCRETE VERIFICATIONS PASSED!`);
  console.log(`Saved complete machine-verifiable certificates to ${outPath}`);
}

main();
