'use strict';

/**
 * Workstream 2A:
 * 1. Exact computational verification of the Bridge Parity Cocycle formula
 *      eps_w(C_z -> C_{z'}) = eta(gamma) * eta(r(z, z'))
 *    for PSL(2, q) with q = 5, 9, 13, 17 (all q === 1 mod 4).
 * 2. Exhaustive Hamiltonian-connectedness / Hamiltonian-laceability verification
 *    for ALL Aut(B_q)-orbits of minimal symmetric generating sets of the Borel
 *    subgroups B_5 (10), B_7 (21), B_8 (56), B_9 (36), B_11 (55), B_13 (78).
 */

const fs = require('fs');
const path = require('path');
const { FiniteGroup } = require('../src/group');
const { computeAutGroup } = require('../src/aut');
const { enumerateMSGSDirect } = require('../src/enum');

// -------------------- Finite Field F_q arithmetic --------------------
// Supports prime fields F_p and F_{p^f} via irreducible polynomial over F_p.
class FiniteField {
  constructor(p, poly) {
    // poly: monic irreducible polynomial of degree f over F_p, [c_0, c_1, ..., c_{f-1}, 1]
    this.p = p;
    this.f = poly ? poly.length - 1 : 1;
    this.q = Math.pow(p, this.f);
    this.poly = poly || [0, 1];
    this._buildTables();
  }

  _buildTables() {
    const p = this.p, f = this.f, q = this.q;
    this.addTbl = new Int32Array(q * q);
    this.subTbl = new Int32Array(q * q);
    this.mulTbl = new Int32Array(q * q);
    this.invTbl = new Int32Array(q).fill(-1);
    this.negTbl = new Int32Array(q);

    const toVec = (x) => {
      const v = new Int32Array(f);
      let t = x;
      for (let i = 0; i < f; i++) { v[i] = t % p; t = Math.floor(t / p); }
      return v;
    };
    const fromVec = (v) => {
      let x = 0, mult = 1;
      for (let i = 0; i < f; i++) { x += ((v[i] % p + p) % p) * mult; mult *= p; }
      return x;
    };
    const vecs = Array.from({ length: q }, (_, i) => toVec(i));

    for (let a = 0; a < q; a++) {
      const va = vecs[a];
      const vneg = new Int32Array(f);
      for (let i = 0; i < f; i++) vneg[i] = (p - va[i]) % p;
      this.negTbl[a] = fromVec(vneg);

      for (let b = 0; b < q; b++) {
        const vb = vecs[b];
        const vadd = new Int32Array(f);
        const vsub = new Int32Array(f);
        for (let i = 0; i < f; i++) {
          vadd[i] = (va[i] + vb[i]) % p;
          vsub[i] = (va[i] - vb[i] + p) % p;
        }
        this.addTbl[a * q + b] = fromVec(vadd);
        this.subTbl[a * q + b] = fromVec(vsub);

        // Polynomial multiplication mod poly
        const prod = new Int32Array(2 * f);
        for (let i = 0; i < f; i++) {
          for (let j = 0; j < f; j++) {
            prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p;
          }
        }
        for (let deg = 2 * f - 2; deg >= f; deg--) {
          const coeff = prod[deg];
          if (coeff !== 0) {
            for (let k = 0; k <= f; k++) {
              prod[deg - f + k] = (prod[deg - f + k] - coeff * this.poly[k] % p + p) % p;
            }
          }
        }
        const res = fromVec(prod.subarray(0, f));
        this.mulTbl[a * q + b] = res;
        if (res === 1) this.invTbl[a] = b;
      }
    }

    // Quadratic character eta on F_q^* (for odd q)
    this.eta = new Int8Array(q);
    if (p > 2) {
      this.eta.fill(-1);
      this.eta[0] = 0;
      for (let a = 1; a < q; a++) {
        const sq = this.mulTbl[a * q + a];
        this.eta[sq] = 1;
      }
    }
  }

  add(a, b) { return this.addTbl[a * this.q + b]; }
  sub(a, b) { return this.subTbl[a * this.q + b]; }
  mul(a, b) { return this.mulTbl[a * this.q + b]; }
  neg(a) { return this.negTbl[a]; }
  inv(a) { return this.invTbl[a]; }
}

function makeField(q) {
  if (q === 5) return new FiniteField(5, null);
  if (q === 7) return new FiniteField(7, null);
  if (q === 8) return new FiniteField(2, [1, 1, 0, 1]); // x^3 + x + 1
  if (q === 9) return new FiniteField(3, [1, 0, 1]);    // x^2 + 1
  if (q === 11) return new FiniteField(11, null);
  if (q === 13) return new FiniteField(13, null);
  if (q === 16) return new FiniteField(2, [1, 1, 0, 0, 1]); // x^4 + x + 1
  if (q === 17) return new FiniteField(17, null);
  throw new Error(`Unsupported q=${q}`);
}

// Build Borel subgroup B_q = { +- [[a, b], [0, a^-1]] } as FiniteGroup
function buildBorelGroup(q) {
  const F = makeField(q);
  const d = (q % 2 === 1) ? 2 : 1;
  // Canonicalize a mod +-1: pick min(a, -a)
  const aReps = [];
  const seenA = new Set();
  for (let a = 1; a < q; a++) {
    const canon = (d === 2) ? Math.min(a, F.neg(a)) : a;
    if (!seenA.has(canon)) {
      seenA.add(canon);
      aReps.push(canon);
    }
  }
  aReps.sort((x, y) => x - y);
  // Put a=1, b=0 at index 0!
  const elems = [];
  const keyToIdx = new Map();
  // Ensure (1, 0) is first
  const pushElem = (a, b) => {
    let ca = a, cb = b;
    if (d === 2) {
      const na = F.neg(a);
      if (na < a) { ca = na; cb = F.neg(b); }
    }
    const key = ca * q + cb;
    if (!keyToIdx.has(key)) {
      keyToIdx.set(key, elems.length);
      elems.push([ca, cb]);
    }
  };
  pushElem(1, 0);
  for (const a of aReps) {
    for (let b = 0; b < q; b++) pushElem(a, b);
  }
  const n = elems.length;
  const mul = new Uint16Array(n * n);
  for (let i = 0; i < n; i++) {
    const [a1, b1] = elems[i];
    const a1inv = F.inv(a1);
    for (let j = 0; j < n; j++) {
      const [a2, b2] = elems[j];
      // [[a1, b1],[0, a1^-1]] * [[a2, b2],[0, a2^-1]] = [[a1*a2, a1*b2 + b1*a2^-1], [0, (a1*a2)^-1]]
      let a3 = F.mul(a1, a2);
      let b3 = F.add(F.mul(a1, b2), F.mul(b1, F.inv(a2)));
      if (d === 2) {
        const na3 = F.neg(a3);
        if (na3 < a3) { a3 = na3; b3 = F.neg(b3); }
      }
      mul[i * n + j] = keyToIdx.get(a3 * q + b3);
    }
  }
  return new FiniteGroup(`B_${q}`, n, mul, { q });
}

// Verify bridge parity cocycle formula on PSL(2, q) for q === 1 mod 4
function verifyCocycleForQ(q) {
  const F = makeField(q);
  // Elements of SL(2, q) / +-I
  const canonMat = (a, b, c, d) => {
    // Canonical representative of +- [[a,b],[c,d]]
    const neg = [F.neg(a), F.neg(b), F.neg(c), F.neg(d)];
    const pos = [a, b, c, d];
    for (let i = 0; i < 4; i++) {
      if (pos[i] !== neg[i]) return pos[i] < neg[i] ? pos : neg;
    }
    return pos;
  };
  const matMul = (M1, M2) => [
    F.add(F.mul(M1[0], M2[0]), F.mul(M1[1], M2[2])),
    F.add(F.mul(M1[0], M2[1]), F.mul(M1[1], M2[3])),
    F.add(F.mul(M1[2], M2[0]), F.mul(M1[3], M2[2])),
    F.add(F.mul(M1[2], M2[1]), F.mul(M1[3], M2[3]))
  ];
  const matInv = (M) => [M[3], F.neg(M[1]), F.neg(M[2]), M[0]];

  // Build B_q matrices (one rep per projective element)
  const borelElems = [];
  const seenA = new Set();
  for (let a = 1; a < q; a++) {
    const ca = Math.min(a, F.neg(a));
    if (seenA.has(ca)) continue;
    seenA.add(ca);
    const ainv = F.inv(ca);
    for (let b = 0; b < q; b++) {
      borelElems.push([ca, b, 0, ainv]);
    }
  }

  // Coset representatives g_z for z in P^1(F_q) = [0..q-1, INF=q]
  const INF = q;
  const gRep = [];
  for (let z = 0; z < q; z++) gRep.push([z, F.neg(1), 1, 0]);
  gRep.push([1, 0, 0, 1]); // INF

  // Generate ALL elements w in PSL(2, q) \ B_q (c != 0)
  const wList = [];
  const seenW = new Set();
  for (let a = 0; a < q; a++) {
    for (let c = 1; c < q; c++) {
      const cinv = F.inv(c);
      for (let d = 0; d < q; d++) {
        // ad - bc = 1 => b = (ad - 1)/c
        const b = F.mul(F.sub(F.mul(a, d), 1), cinv);
        const cm = canonMat(a, b, c, d);
        const key = cm.join(',');
        if (!seenW.has(key)) {
          seenW.add(key);
          wList.push(cm);
        }
      }
    }
  }

  // Action of M on infinity: M(inf) = a/c if c != 0 else INF
  const cosetOfMat = (M) => (M[2] === 0) ? INF : F.mul(M[0], F.inv(M[2]));

  // Test ALL w in PSL(2, q) \ B_q (or all for q<=13, and 200 diverse for q=17)
  const testW = (q <= 13) ? wList : wList.filter((_, idx) => idx % Math.ceil(wList.length / 200) === 0);
  let totalChecks = 0;
  let mismatches = 0;
  let bridgeSizeMismatches = 0;
  const expectedK = (q - 1) / 2;

  for (const w of testW) {
    const gamma = w[2];
    const etaGamma = F.eta[gamma];
    // For each ordered pair (z, z') with z != z', check all h in B_q such that (g_z h w) is in g_{z'} B_q
    for (let z = 0; z <= q; z++) {
      const gz = gRep[z];
      const counts = new Int32Array(q + 1);
      for (const h of borelElems) {
        const x = matMul(gz, h);
        const xw = matMul(x, w);
        const z2 = cosetOfMat(xw);
        if (z2 === z) continue;
        counts[z2]++;
        // Compute h' = g_{z2}^{-1} xw (must be upper triangular!)
        const hp = matMul(matInv(gRep[z2]), xw);
        if (hp[2] !== 0) {
          throw new Error(`hp not upper triangular!`);
        }
        const chiH = F.eta[h[0]];
        const chiHp = F.eta[hp[0]];
        const empirical = chiH * chiHp;
        // Theoretical formula: eta(gamma) * eta(r(z, z2))
        let rVal;
        if (z === INF) rVal = F.neg(1);
        else if (z2 === INF) rVal = 1;
        else rVal = F.sub(z2, z);
        const predicted = etaGamma * F.eta[rVal];
        totalChecks++;
        if (empirical !== predicted) mismatches++;
      }
      for (let z2 = 0; z2 <= q; z2++) {
        if (z2 !== z && counts[z2] !== expectedK) bridgeSizeMismatches++;
      }
    }
  }

  return {
    q,
    pslOrder: q * (q * q - 1) / 2,
    borelOrder: borelElems.length,
    k: expectedK,
    totalNonBorelW: wList.length,
    testedW: testW.length,
    totalBridgeChecks: totalChecks,
    formulaMismatches: mismatches,
    bridgeSizeMismatches
  };
}

// -------------------- Exhaustive Hamiltonian-connected / laceable test on B_q --------------------
function findHamPathFixed(G, sElems, target, maxRestarts = 250) {
  const n = G.n;
  const deg = sElems.length;
  const adj = Array.from({ length: n }, (_, v) => sElems.map(s => G.mul[v * n + s]));

  // Exact forced-move DFS for small n <= 22 or cubic n <= 100
  if (n <= 22 || (deg === 3 && n <= 100)) {
    const path = new Int32Array(n);
    const vis = new Uint8Array(n);
    path[0] = 0; vis[0] = 1;
    let nodes = 0;
    const MAX_NODES = n <= 22 ? 200000 : 1200000;
    function dfs(depth, cur) {
      if (++nodes > MAX_NODES) return false;
      if (depth === n - 1) {
        if (adj[cur].includes(target)) { path[depth] = target; return true; }
        return false;
      }
      if (deg === 3) {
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
      const cands = [];
      for (const nb of adj[cur]) {
        if (vis[nb] || nb === target) continue;
        let cnt = 0;
        for (const nn of adj[nb]) if (!vis[nn] && nn !== target) cnt++;
        cands.push([cnt, nb]);
      }
      cands.sort((a, b) => a[0] - b[0]);
      for (let i = 0; i < cands.length; i++) {
        const nb = cands[i][1];
        vis[nb] = 1; path[depth] = nb;
        if (dfs(depth + 1, nb)) return true;
        vis[nb] = 0;
      }
      return false;
    }
    if (dfs(1, 0)) return Array.from(path);
    if (n <= 22 && nodes <= MAX_NODES) return null; // proved impossible
  }

  // Dummy-vertex Posa rotation with cycle-opening and lastEnd avoidance
  const N = n + 1;
  const adjN = Array.from({ length: N }, (_, v) => v < n ? adj[v].slice() : [0, target]);
  adjN[0].push(n); adjN[target].push(n);
  const isAdj = (u, v) => adjN[u].includes(v);

  let seed = (target * 2654435761 + n * 131 + deg * 17) >>> 0;
  function rand() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed >>> 0; }

  const path = new Int32Array(N);
  const pos = new Int32Array(N);
  const tmpPath = new Int32Array(N);
  const hasUnvis = v => adjN[v].some(u => pos[u] === -1);
  function revSuffix(fromIdx, len) {
    let l = fromIdx, r = len - 1;
    while (l < r) {
      const vl = path[l], vr = path[r];
      path[l] = vr; path[r] = vl;
      pos[vr] = l; pos[vl] = r;
      l++; r--;
    }
  }

  const maxRot = Math.max(4000, N * 50);
  for (let attempt = 0; attempt < maxRestarts; attempt++) {
    pos.fill(-1);
    const start = attempt === 0 ? n : (rand() % N);
    path[0] = start; pos[start] = 0;
    let len = 1, rotCount = 0, lastEnd = -1;

    while (rotCount < maxRot) {
      if (len === N) {
        const vStart = path[0], vEnd = path[N - 1];
        if (isAdj(vEnd, vStart)) {
          const idxN = pos[n];
          const res = new Array(n);
          for (let k = 1; k < N; k++) res[k - 1] = path[(idxN + k) % N];
          if (res[0] === target) res.reverse();
          if (res[0] === 0 && res[n - 1] === target) return res;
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
          const idxN = pos[n];
          const res = new Array(n);
          for (let k = 1; k < N; k++) res[k - 1] = path[(idxN + k) % N];
          if (res[0] === target) res.reverse();
          if (res[0] === 0 && res[n - 1] === target) return res;
        }
        if (chosenIdx === -1) { for (let j = 0; j < aT.length; j++) { const wi = pos[aT[j]]; if (wi < N - 2) { chosenIdx = wi; break; } } }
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
        let d = 0; for (const nn of adjN[u]) if (pos[nn] === -1) d++;
        if (d < bestDeg) { bestDeg = d; bestU = u; ties = 1; }
        else if (d === bestDeg && rand() % (++ties) === 0) bestU = u;
      }
      if (bestU !== -1) { path[len] = bestU; pos[bestU] = len; len++; lastEnd = -1; continue; }

      const vStart = path[0];
      if (hasUnvis(vStart)) { revSuffix(0, len); lastEnd = -1; continue; }
      if (len >= 3 && isAdj(vEnd, vStart)) {
        let openI = -1, openTies = 0;
        for (let i = 0; i < len; i++) if (hasUnvis(path[i]) && rand() % (++openTies) === 0) openI = i;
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
        if (hasUnvis(newEnd) && rand() % (++extTies) === 0) extIdx = wi;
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

function testBorelGroupFiber(q) {
  const G = buildBorelGroup(q);
  const aut = computeAutGroup(G);
  const enumRes = enumerateMSGSDirect(G, aut.pairAuts);

  let nonBipCount = 0, nonBipHamConn = 0;
  let bipCount = 0, bipHamLace = 0;
  const failures = [];

  for (let oid = 0; oid < enumRes.reps.length; oid++) {
    const orb = enumRes.reps[oid];
    const sElems = [];
    for (const pid of orb.pairs) {
      const p = G.pairs[pid];
      sElems.push(p.a);
      if (p.b !== p.a) sElems.push(p.b);
    }
    sElems.sort((a, b) => a - b);

    // Check bipartiteness
    const color = new Int8Array(G.n).fill(-1);
    color[0] = 0;
    const queue = [0];
    let isBip = true;
    while (queue.length > 0 && isBip) {
      const u = queue.shift();
      for (const s of sElems) {
        const v = G.mul[u * G.n + s];
        if (color[v] === -1) { color[v] = 1 - color[u]; queue.push(v); }
        else if (color[v] === color[u]) { isBip = false; break; }
      }
    }

    // Compute stabilizer of S in aut.elements to reduce endpoints!
    const inS = new Uint8Array(G.n);
    for (const s of sElems) inS[s] = 1;
    const stab = [];
    for (const phi of aut.auts) {
      let ok = true;
      for (const s of sElems) if (!inS[phi[s]]) { ok = false; break; }
      if (ok) stab.push(phi);
    }
    // Orbits of stab on valid target endpoints
    const seenT = new Uint8Array(G.n);
    seenT[0] = 1;
    const targets = [];
    for (let x = 1; x < G.n; x++) {
      if (seenT[x]) continue;
      if (isBip && color[x] !== 1) continue;
      targets.push(x);
      for (const phi of stab) seenT[phi[x]] = 1;
    }

    let allOk = true;
    const failedTargets = [];
    for (const t of targets) {
      const p = findHamPathFixed(G, sElems, t, 150);
      if (!p) { allOk = false; failedTargets.push(t); }
    }

    if (isBip) {
      bipCount++;
      if (allOk) bipHamLace++;
      else failures.push({ oid, degree: sElems.length, rank: orb.pairs.length, isBip: true, failedTargets });
    } else {
      nonBipCount++;
      if (allOk) nonBipHamConn++;
      else failures.push({ oid, degree: sElems.length, rank: orb.pairs.length, isBip: false, failedTargets });
    }
  }

  return {
    q,
    groupName: G.name,
    order: G.n,
    abelianizationOrder: G.n / G.derived.length,
    autOrder: aut.order,
    numOrbits: enumRes.reps.length,
    totalMSGS: enumRes.totalMSGS.toString(),
    nonBipartiteOrbits: nonBipCount,
    nonBipartiteHamConnected: nonBipHamConn,
    bipartiteOrbits: bipCount,
    bipartiteHamLaceable: bipHamLace,
    failures
  };
}

function main() {
  console.log('=== PART 1: Bridge Parity Cocycle Verification (q === 1 mod 4) ===');
  const cocycleResults = [];
  for (const q of [5, 9, 13, 17]) {
    const r = verifyCocycleForQ(q);
    cocycleResults.push(r);
    console.log(`  PSL(2,${q}) (ord ${r.pslOrder}): tested ${r.testedW}/${r.totalNonBorelW} non-Borel w, ${r.totalBridgeChecks} bridge checks -> formula mismatches=${r.formulaMismatches}, size mismatches=${r.bridgeSizeMismatches}`);
  }

  console.log('\n=== PART 2: Exhaustive Fiber Property (Ham-Connected / Ham-Laceable) for B_q ===');
  const fiberResults = [];
  for (const q of [5, 7, 8, 9, 11, 13]) {
    const t0 = Date.now();
    const r = testBorelGroupFiber(q);
    r.elapsedMs = Date.now() - t0;
    fiberResults.push(r);
    console.log(`  B_${q} (ord ${r.order}, |B^ab|=${r.abelianizationOrder}, |Aut|=${r.autOrder}): ${r.numOrbits} orbits (${r.totalMSGS} MSGS) -> nonBip ${r.nonBipartiteHamConnected}/${r.nonBipartiteOrbits} HC, bip ${r.bipartiteHamLaceable}/${r.bipartiteOrbits} HL, failures=${r.failures.length} [${r.elapsedMs}ms]`);
    if (r.failures.length > 0) console.log('    Failures:', JSON.stringify(r.failures));
  }

  const outPath = path.join(__dirname, 'borel_fiber_and_cocycle_results.json');
  fs.writeFileSync(outPath, JSON.stringify({ cocycleResults, fiberResults }, null, 2));
  console.log(`\nSaved to ${outPath}`);
}

main();
