'use strict';

/**
 * 100% INDEPENDENT Anti-Missed-Orbit Randomized Completeness Stress-Test
 * AND full O(n^3) associativity verifier for ALL 30 certificates.
 * ZERO imports from src/.
 *
 * For EVERY ONE of the 30 groups, generates 2,000 diverse random minimal symmetric
 * generating sets (60,000 total!) using 5 adversarial strategies:
 *   - Strategy A (400): Uniform random greedy shrink from full P(G)
 *   - Strategy B (400): Uniform random addition until generating, then random-order shrink
 *   - Strategy C (400): Low-order / involution-biased grow + shrink (targets cubic/quartic & high-rank!)
 *   - Strategy D (400): High-order-biased grow + shrink (targets rank-2 high-order pairs)
 *   - Strategy E (400): Adversarial slow-growth (picks elements creating smallest proper supergroup) + shrink
 *                       (specifically hunts for rare rank-4 and rank-5 orbits!)
 *
 * Every single sampled MSGS is verified to be a genuine MSGS, canonicalized under Aut(G),
 * and checked for membership in the certificate's orbit table. Even 1 miss = CRITICAL FAILURE!
 */

const fs = require('fs');
const path = require('path');

const CERT_DIR = path.join(__dirname, '..', 'certificates');

// Independent SplitMix32 PRNG
function makeRng(seed) {
  let s = seed >>> 0;
  return function next() {
    s = (s + 0x9e3779b9) >>> 0;
    let t = s ^ (s >>> 16);
    t = Math.imul(t, 0x21f0aaad);
    t = t ^ (t >>> 15);
    t = Math.imul(t, 0x735a2d97);
    return (t ^ (t >>> 15)) >>> 0;
  };
}

function shuffle(arr, rng) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = rng() % (i + 1);
    const tmp = arr[i];
    arr[i] = arr[j];
    arr[j] = tmp;
  }
}

function closureSize(n, mul, elems) {
  const vis = new Uint8Array(n);
  vis[0] = 1;
  const q = [0];
  for (let h = 0; h < q.length; h++) {
    const base = q[h] * n;
    for (let i = 0; i < elems.length; i++) {
      const y = mul[base + elems[i]];
      if (!vis[y]) {
        vis[y] = 1;
        q.push(y);
      }
    }
  }
  return q.length;
}

function pairsToElems(pairs, pairIds) {
  const res = [];
  for (let i = 0; i < pairIds.length; i++) {
    const p = pairs[pairIds[i]];
    res.push(p[0]);
    if (p.length === 2) res.push(p[1]);
  }
  return res;
}

function shrinkToMSGS(n, mul, pairs, candPairs, rng) {
  const cur = candPairs.slice();
  shuffle(cur, rng);
  const kept = cur.slice();
  // Try removing each element in shuffled order
  for (let idx = 0; idx < cur.length; idx++) {
    const target = cur[idx];
    const pos = kept.indexOf(target);
    if (pos < 0) continue;
    const trial = kept.slice(0, pos).concat(kept.slice(pos + 1));
    if (closureSize(n, mul, pairsToElems(pairs, trial)) === n) {
      kept.splice(pos, 1);
    }
  }
  kept.sort((a, b) => a - b);
  return kept;
}

function canonicalKey(pairIds, pairAuts) {
  const k = pairIds.length;
  let best = null;
  const buf = new Array(k);
  for (let ai = 0; ai < pairAuts.length; ai++) {
    const perm = pairAuts[ai];
    for (let i = 0; i < k; i++) buf[i] = perm[pairIds[i]];
    buf.sort((a, b) => a - b);
    const key = buf.join(',');
    if (best === null || key < best) best = key;
  }
  return best;
}

function auditGroupStress(filePath, samplesPerStrategy = 400) {
  const cert = JSON.parse(fs.readFileSync(filePath, 'utf8'));
  const name = cert.groupName;
  const n = cert.invariants.order;
  const mul = Uint16Array.from(cert.multiplicationTableFlat);
  const pairs = cert.atomicPairs;
  const m = pairs.length;

  // Full O(n^3) associativity check
  for (let a = 0; a < n; a++) {
    const ab0 = a * n;
    for (let b = 0; b < n; b++) {
      const ab = mul[ab0 + b] * n;
      const bb = b * n;
      for (let c = 0; c < n; c++) {
        if (mul[ab + c] !== mul[ab0 + mul[bb + c]]) {
          throw new Error(`${name}: O(n^3) associativity failed at (${a},${b},${c})`);
        }
      }
    }
  }

  // Build element orders & elemToPair
  const elemOrder = new Uint16Array(n);
  for (let x = 0; x < n; x++) {
    let cur = x;
    let ord = 1;
    while (cur !== 0) {
      cur = mul[cur * n + x];
      ord++;
    }
    elemOrder[x] = ord;
  }
  const elemToPair = new Int32Array(n).fill(-1);
  for (let pi = 0; pi < m; pi++) {
    for (const x of pairs[pi]) elemToPair[x] = pi;
  }

  // Expand Aut(G)
  const autGens = cert.autGroup.generators;
  const idPerm = Uint16Array.from({ length: n }, (_, i) => i);
  const pKey = (p) => {
    let s = '';
    for (let i = 0; i < p.length; i++) s += String.fromCharCode(p[i] + 33);
    return s;
  };
  const autSet = new Set([pKey(idPerm)]);
  const autList = [idPerm];
  for (let h = 0; h < autList.length; h++) {
    const cur = autList[h];
    for (let gi = 0; gi < autGens.length; gi++) {
      const gen = autGens[gi];
      const nxt = new Uint16Array(n);
      for (let i = 0; i < n; i++) nxt[i] = cur[gen[i]];
      const k = pKey(nxt);
      if (!autSet.has(k)) {
        autSet.add(k);
        autList.push(nxt);
      }
    }
  }
  const pairAuts = autList.map((p) => {
    const pp = new Uint16Array(m);
    for (let pi = 0; pi < m; pi++) pp[pi] = elemToPair[p[pairs[pi][0]]];
    return pp;
  });

  // Index certificate orbits by canonical lex-min string key
  const certOrbitKeys = new Set();
  for (const orb of cert.orbits) {
    certOrbitKeys.add(canonicalKey(orb.pairs, pairAuts));
  }
  if (certOrbitKeys.size !== cert.orbits.length) {
    throw new Error(`${name}: duplicate canonical orbit in certificate!`);
  }

  const allPairIds = Array.from({ length: m }, (_, i) => i);
  const pairOrders = allPairIds.map((pi) => elemOrder[pairs[pi][0]]);
  const lowOrderSorted = allPairIds.slice().sort((a, b) => pairOrders[a] - pairOrders[b]);
  const highOrderSorted = allPairIds.slice().sort((a, b) => pairOrders[b] - pairOrders[a]);

  const rng = makeRng(0x517cc1b7 ^ (n * 1009 + m * 37));
  const hitOrbits = new Set();
  let maxRankSampled = 0;
  let misses = 0;
  const totalSamples = samplesPerStrategy * 5;

  function verifySample(msgs) {
    // Double-check genuine MSGS
    if (closureSize(n, mul, pairsToElems(pairs, msgs)) !== n) {
      throw new Error(`${name}: sampled set does not generate G!`);
    }
    for (let i = 0; i < msgs.length; i++) {
      const sub = msgs.slice(0, i).concat(msgs.slice(i + 1));
      if (closureSize(n, mul, pairsToElems(pairs, sub)) === n) {
        throw new Error(`${name}: sampled set is not minimal!`);
      }
    }
    if (msgs.length > maxRankSampled) maxRankSampled = msgs.length;
    const ck = canonicalKey(msgs, pairAuts);
    if (!certOrbitKeys.has(ck)) {
      misses++;
      console.error(`  [CRITICAL MISS!!] ${name}: sampled MSGS ${JSON.stringify(msgs)} (canon=${ck}) NOT IN CERTIFICATE!`);
    } else {
      hitOrbits.add(ck);
    }
  }

  // Strategy A: Uniform random greedy shrink from full P(G)
  for (let s = 0; s < samplesPerStrategy; s++) {
    const msgs = shrinkToMSGS(n, mul, pairs, allPairIds, rng);
    verifySample(msgs);
  }

  // Strategy B: Uniform random grow + shrink
  for (let s = 0; s < samplesPerStrategy; s++) {
    const perm = allPairIds.slice();
    shuffle(perm, rng);
    const chosen = [];
    for (let i = 0; i < m; i++) {
      chosen.push(perm[i]);
      if (closureSize(n, mul, pairsToElems(pairs, chosen)) === n) break;
    }
    verifySample(shrinkToMSGS(n, mul, pairs, chosen, rng));
  }

  // Strategy C: Low-order / involution-biased grow + shrink
  for (let s = 0; s < samplesPerStrategy; s++) {
    // Perturb low-order sorting with random noise
    const weighted = lowOrderSorted.map((pi, idx) => ({
      pi,
      score: pairOrders[pi] * 10 + (rng() % 25),
    }));
    weighted.sort((a, b) => a.score - b.score);
    const chosen = [];
    for (let i = 0; i < m; i++) {
      chosen.push(weighted[i].pi);
      if (closureSize(n, mul, pairsToElems(pairs, chosen)) === n) break;
    }
    verifySample(shrinkToMSGS(n, mul, pairs, chosen, rng));
  }

  // Strategy D: High-order-biased grow + shrink
  for (let s = 0; s < samplesPerStrategy; s++) {
    const weighted = highOrderSorted.map((pi) => ({
      pi,
      score: -pairOrders[pi] * 10 + (rng() % 25),
    }));
    weighted.sort((a, b) => a.score - b.score);
    const chosen = [];
    for (let i = 0; i < m; i++) {
      chosen.push(weighted[i].pi);
      if (closureSize(n, mul, pairsToElems(pairs, chosen)) === n) break;
    }
    verifySample(shrinkToMSGS(n, mul, pairs, chosen, rng));
  }

  // Strategy E: Adversarial slow-growth (hunts high-rank MSGS!)
  for (let s = 0; s < samplesPerStrategy; s++) {
    const chosen = [];
    const inSub = new Uint8Array(n);
    inSub[0] = 1;
    let curSize = 1;
    while (curSize < n) {
      // Sample 12 random pairs outside current subgroup, pick the one yielding SMALLEST proper supergroup
      let bestP = -1;
      let bestSize = n + 1;
      for (let t = 0; t < 12; t++) {
        const cand = rng() % m;
        if (inSub[pairs[cand][0]]) continue;
        const trial = chosen.concat(cand);
        const sz = closureSize(n, mul, pairsToElems(pairs, trial));
        if (sz < bestSize) {
          bestSize = sz;
          bestP = cand;
        }
      }
      if (bestP === -1) {
        // Fallback: pick any pair outside inSub
        for (let pi = 0; pi < m; pi++) {
          if (!inSub[pairs[pi][0]]) {
            bestP = pi;
            break;
          }
        }
      }
      chosen.push(bestP);
      // Recompute exact subgroup membership
      const elems = pairsToElems(pairs, chosen);
      inSub.fill(0);
      inSub[0] = 1;
      const q = [0];
      for (let h = 0; h < q.length; h++) {
        const base = q[h] * n;
        for (let i = 0; i < elems.length; i++) {
          const y = mul[base + elems[i]];
          if (!inSub[y]) {
            inSub[y] = 1;
            q.push(y);
          }
        }
      }
      curSize = q.length;
    }
    verifySample(shrinkToMSGS(n, mul, pairs, chosen, rng));
  }

  return {
    name,
    order: n,
    certOrbits: cert.orbits.length,
    samples: totalSamples,
    misses,
    distinctOrbitsHit: hitOrbits.size,
    maxRankSampled,
    certMaxRank: cert.enumeration.maxRank,
  };
}

const t0 = Date.now();
const files = fs.readdirSync(CERT_DIR).filter((f) => f.endsWith('.json')).sort();
console.log(`=== INDEPENDENT COMPLETENESS STRESS-TEST + FULL O(n^3) ASSOCIATIVITY (${files.length} groups, 2000 MSGS/group = 60,000 total) ===\n`);

let totalSamples = 0;
let totalMisses = 0;

for (const f of files) {
  const ts = Date.now();
  const r = auditGroupStress(path.join(CERT_DIR, f), 400);
  totalSamples += r.samples;
  totalMisses += r.misses;
  const pct = ((100 * r.distinctOrbitsHit) / r.certOrbits).toFixed(1);
  console.log(
    `  [${r.misses === 0 ? 'PASS' : 'FAIL'}] ${r.name.padEnd(14)} |G|=${String(r.order).padStart(3)} ` +
    `hits=${r.samples - r.misses}/${r.samples} misses=${r.misses} ` +
    `orbitsCovered=${String(r.distinctOrbitsHit).padStart(4)}/${String(r.certOrbits).padStart(4)} (${pct.padStart(5)}%) ` +
    `maxRankSampled=${r.maxRankSampled}/${r.certMaxRank} (${Date.now() - ts}ms)`
  );
}

console.log(`\n=== STRESS-TEST SUMMARY ===`);
console.log(`  Total random MSGS verified: ${totalSamples}`);
console.log(`  Total MISSING orbits found: ${totalMisses}`);
console.log(`  Total elapsed: ${((Date.now() - t0) / 1000).toFixed(2)}s`);
if (totalMisses > 0) process.exit(1);
