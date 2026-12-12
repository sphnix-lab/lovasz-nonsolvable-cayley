'use strict';

/**
 * Completely standalone independent auditor for Lovász Cayley certificates.
 * Imports NOTHING from group.js / aut.js / enum.js / hamiltonian.js.
 * Audits every *.json file in certificates/:
 *   1. Group axioms (identity, inverses, associativity) on multiplicationTableFlat.
 *   2. Exact atomic pairs partition of G \ {0}.
 *   3. Every Aut(G) generator is a bijective homomorphism, and their closure matches autGroup.order.
 *   4. Every orbit rep S is a genuine minimal symmetric generating set (via direct subgroup BFS).
 *   5. Every orbit rep's exact Aut(G)-orbit size matches orbitSize, all orbits are pairwise disjoint,
 *      and sum(orbitSize) == totalMSGS.
 *   6. Every hamiltonianCycle is a valid Hamiltonian cycle of length |G| in Cay(G, S).
 */

const fs = require('fs');
const path = require('path');

function auditCertificate(filePath) {
  const cert = JSON.parse(fs.readFileSync(filePath, 'utf8'));
  const name = cert.groupName;
  const n = cert.invariants.order;
  const mul = cert.multiplicationTableFlat;

  if (mul.length !== n * n) throw new Error(`${name}: bad mul table length`);

  // 1. Group axioms
  for (let x = 0; x < n; x++) {
    if (mul[x] !== x || mul[x * n] !== x) throw new Error(`${name}: 0 not identity`);
  }
  const inv = new Int32Array(n).fill(-1);
  for (let a = 0; a < n; a++) {
    const seen = new Uint8Array(n);
    for (let b = 0; b < n; b++) {
      const c = mul[a * n + b];
      if (c < 0 || c >= n || seen[c]) throw new Error(`${name}: row ${a} not bijection`);
      seen[c] = 1;
      if (c === 0) inv[a] = b;
    }
    if (inv[a] < 0 || mul[inv[a] * n + a] !== 0) throw new Error(`${name}: inverse error at ${a}`);
  }
  for (let a = 0; a < n; a++) {
    const ab0 = a * n;
    for (let b = 0; b < n; b++) {
      const ab = mul[ab0 + b] * n;
      const bb = b * n;
      for (let c = 0; c < n; c++) {
        if (mul[ab + c] !== mul[ab0 + mul[bb + c]]) {
          throw new Error(`${name}: associativity failed at (${a},${b},${c})`);
        }
      }
    }
  }

  // 2. Atomic pairs
  const pairs = cert.atomicPairs;
  const seenElem = new Uint8Array(n);
  seenElem[0] = 1;
  const elemToPair = new Int32Array(n).fill(-1);
  for (let pi = 0; pi < pairs.length; pi++) {
    const p = pairs[pi];
    if (p.length === 1) {
      const x = p[0];
      if (x <= 0 || x >= n || inv[x] !== x || seenElem[x]) throw new Error(`${name}: bad involution pair ${pi}`);
      seenElem[x] = 1;
      elemToPair[x] = pi;
    } else if (p.length === 2) {
      const [x, y] = p;
      if (x <= 0 || y <= 0 || x >= n || y >= n || inv[x] !== y || x === y || seenElem[x] || seenElem[y]) {
        throw new Error(`${name}: bad inverse pair ${pi}`);
      }
      seenElem[x] = 1;
      seenElem[y] = 1;
      elemToPair[x] = pi;
      elemToPair[y] = pi;
    } else {
      throw new Error(`${name}: invalid pair size at ${pi}`);
    }
  }
  for (let x = 1; x < n; x++) {
    if (!seenElem[x]) throw new Error(`${name}: element ${x} missing from atomicPairs`);
  }

  // 3. Verify Aut(G) generators and expand full group
  const autGens = cert.autGroup.generators;
  for (let gi = 0; gi < autGens.length; gi++) {
    const g = autGens[gi];
    if (g.length !== n || g[0] !== 0) throw new Error(`${name}: bad aut gen ${gi}`);
    const s = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      if (g[i] < 0 || g[i] >= n || s[g[i]]) throw new Error(`${name}: aut gen ${gi} not bijective`);
      s[g[i]] = 1;
    }
    for (let a = 0; a < n; a++) {
      const ab = a * n;
      const gab = g[a] * n;
      for (let b = 0; b < n; b++) {
        if (g[mul[ab + b]] !== mul[gab + g[b]]) {
          throw new Error(`${name}: aut gen ${gi} not homomorphism at (${a},${b})`);
        }
      }
    }
  }

  // Expand Aut(G) from generators
  const idPerm = Array.from({ length: n }, (_, i) => i);
  const permKey = (p) => {
    let s = '';
    for (let i = 0; i < p.length; i++) s += String.fromCharCode(p[i] + 33);
    return s;
  };
  const autSet = new Set([permKey(idPerm)]);
  const autList = [idPerm];
  for (let h = 0; h < autList.length; h++) {
    const cur = autList[h];
    for (let gi = 0; gi < autGens.length; gi++) {
      const gen = autGens[gi];
      const nxt = new Array(n);
      for (let i = 0; i < n; i++) nxt[i] = cur[gen[i]];
      const k = permKey(nxt);
      if (!autSet.has(k)) {
        autSet.add(k);
        autList.push(nxt);
      }
    }
  }
  if (autList.length !== cert.autGroup.order) {
    throw new Error(`${name}: generated Aut(G) order ${autList.length} != ${cert.autGroup.order}`);
  }

  // Induced permutations on pairs
  const m = pairs.length;
  const pairAuts = autList.map((p) => {
    const pp = new Uint16Array(m);
    for (let pi = 0; pi < m; pi++) pp[pi] = elemToPair[p[pairs[pi][0]]];
    return pp;
  });

  // Subgroup closure helper
  function closureSize(elems) {
    const vis = new Uint8Array(n);
    vis[0] = 1;
    const q = [0];
    for (let h = 0; h < q.length; h++) {
      const xBase = q[h] * n;
      for (let i = 0; i < elems.length; i++) {
        const y = mul[xBase + elems[i]];
        if (!vis[y]) {
          vis[y] = 1;
          q.push(y);
        }
      }
    }
    return q.length;
  }

  // 4, 5, 6: Verify every orbit representative
  const seenCanonOrbits = new Set();
  let sumOrbits = 0n;

  for (const orb of cert.orbits) {
    // Reconstruct elements from pairs and compare with orb.elements
    const elems = [];
    for (const pi of orb.pairs) {
      for (const x of pairs[pi]) elems.push(x);
    }
    elems.sort((a, b) => a - b);
    if (elems.length !== orb.elements.length || elems.some((v, idx) => v !== orb.elements[idx])) {
      throw new Error(`${name} orbit ${orb.id}: elements mismatch`);
    }
    if (elems.length !== orb.degree) throw new Error(`${name} orbit ${orb.id}: degree mismatch`);

    // Minimal generating set check
    if (closureSize(elems) !== n) throw new Error(`${name} orbit ${orb.id}: does not generate G`);
    for (let omit = 0; omit < orb.pairs.length; omit++) {
      const sub = [];
      for (let i = 0; i < orb.pairs.length; i++) {
        if (i === omit) continue;
        for (const x of pairs[orb.pairs[i]]) sub.push(x);
      }
      if (closureSize(sub) === n) {
        throw new Error(`${name} orbit ${orb.id}: redundant pair at index ${omit}`);
      }
    }

    // Exact Aut(G)-orbit computation & disjointness check
    const k = orb.pairs.length;
    const orbitKeys = new Set();
    let minKey = null;
    for (let ai = 0; ai < pairAuts.length; ai++) {
      const perm = pairAuts[ai];
      const img = new Array(k);
      for (let i = 0; i < k; i++) img[i] = perm[orb.pairs[i]];
      img.sort((a, b) => a - b);
      const key = img.join(',');
      orbitKeys.add(key);
      if (minKey === null || key < minKey) minKey = key;
    }
    if (orbitKeys.size !== orb.orbitSize) {
      throw new Error(`${name} orbit ${orb.id}: orbitSize ${orb.orbitSize} != actual ${orbitKeys.size}`);
    }
    if (seenCanonOrbits.has(minKey)) {
      throw new Error(`${name} orbit ${orb.id}: DUPLICATE orbit detected!`);
    }
    seenCanonOrbits.add(minKey);
    sumOrbits += BigInt(orb.orbitSize);

    // Hamiltonian cycle verification
    const cyc = orb.hamiltonianCycle;
    if (!cyc || cyc.length !== n) throw new Error(`${name} orbit ${orb.id}: missing/wrong-length cycle`);
    const inS = new Uint8Array(n);
    for (const s of elems) inS[s] = 1;
    const vis = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const u = cyc[i];
      if (u < 0 || u >= n || vis[u]) throw new Error(`${name} orbit ${orb.id}: invalid/dup vertex in cycle`);
      vis[u] = 1;
      const v = cyc[(i + 1) % n];
      const diff = mul[inv[u] * n + v];
      if (!inS[diff]) throw new Error(`${name} orbit ${orb.id}: non-edge (${u},${v}) in cycle`);
    }
  }

  if (sumOrbits.toString() !== cert.enumeration.totalMSGS) {
    throw new Error(`${name}: sum(orbitSize)=${sumOrbits} != totalMSGS=${cert.enumeration.totalMSGS}`);
  }
  if (cert.orbits.length !== cert.enumeration.numOrbits) {
    throw new Error(`${name}: orbits.length != numOrbits`);
  }

  return {
    name,
    order: n,
    aut: autList.length,
    orbits: cert.orbits.length,
    totalMSGS: sumOrbits.toString(),
    status: 'PASS',
  };
}

const certDir = path.join(__dirname, '..', 'certificates');
const files = fs.readdirSync(certDir).filter((f) => f.endsWith('.json')).sort();
console.log(`=== INDEPENDENT STANDALONE AUDIT OF ${files.length} CERTIFICATES ===\n`);

const t0 = Date.now();
const results = [];
let totalOrbitsAudited = 0;
let totalMSGSAudited = 0n;

for (const f of files) {
  const tStart = Date.now();
  const res = auditCertificate(path.join(certDir, f));
  const dt = Date.now() - tStart;
  totalOrbitsAudited += res.orbits;
  totalMSGSAudited += BigInt(res.totalMSGS);
  console.log(`  [PASS] ${res.name.padEnd(15)} |G|=${String(res.order).padStart(3)}  |Aut|=${String(res.aut).padStart(4)}  orbits=${String(res.orbits).padStart(4)}  totalMSGS=${res.totalMSGS.padStart(7)}  (${dt}ms)`);
  results.push(res);
}

console.log(`\nALL ${results.length}/${files.length} CERTIFICATES PASSED 100% INDEPENDENT AUDIT!`);
console.log(`Total orbits independently verified: ${totalOrbitsAudited}`);
console.log(`Total minimal symmetric generating sets covered: ${totalMSGSAudited.toString()}`);
console.log(`Total audit time: ${Date.now() - t0}ms`);
