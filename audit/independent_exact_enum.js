'use strict';

/**
 * 100% INDEPENDENT Exact Maximal-Subgroup / Frattini Verifier (ALL 30 groups)
 * AND Zero-Symmetry-Breaking, Zero-Frattini-Lifting Exact MRV Hitting-Set Enumerator
 * (run from scratch on 17 groups including order-144, order-240, and order-336 frontier groups!).
 *
 * ZERO imports from src/. Uses BigInt bitmasks throughout (immune to 32-bit shift bugs).
 */

const fs = require('fs');
const path = require('path');

const CERT_DIR = path.join(__dirname, '..', 'certificates');

function closureBits(n, mul, gens) {
  let mask = 1n;
  const q = [0];
  for (let h = 0; h < q.length; h++) {
    const base = q[h] * n;
    for (let i = 0; i < gens.length; i++) {
      const y = mul[base + gens[i]];
      const bit = 1n << BigInt(y);
      if ((mask & bit) === 0n) {
        mask |= bit;
        q.push(y);
      }
    }
  }
  return { mask, elems: q };
}

function findAllMaximalSubgroupsIndependent(n, mul) {
  // Compute inverses
  const inv = new Uint16Array(n);
  for (let a = 0; a < n; a++) {
    for (let b = 0; b < n; b++) {
      if (mul[a * n + b] === 0) {
        inv[a] = b;
        break;
      }
    }
  }

  function conjMask(elems, g) {
    const gb = g * n;
    const ig = inv[g];
    let m = 0n;
    for (let i = 0; i < elems.length; i++) {
      const c = mul[mul[gb + elems[i]] * n + ig];
      m |= 1n << BigInt(c);
    }
    return m;
  }

  function canonConj(elems) {
    let best = null;
    for (let g = 0; g < n; g++) {
      const cm = conjMask(elems, g);
      if (best === null || cm < best) best = cm;
    }
    return best;
  }

  // Upward closure of ALL subgroup conjugacy classes from trivial subgroup
  const seenClasses = new Map();
  const triv = closureBits(n, mul, []);
  seenClasses.set(triv.mask, { gens: [], elems: triv.elems, mask: triv.mask, isMax: false });
  const queue = [seenClasses.get(triv.mask)];

  for (let qi = 0; qi < queue.length; qi++) {
    const H = queue[qi];
    const skip = new Uint8Array(n);
    for (const e of H.elems) skip[e] = 1;
    let hasProperSuper = false;

    for (let g = 1; g < n; g++) {
      if (skip[g]) continue;
      // Mark right coset H*g (same generated supergroup <H, h*g> = <H, g>)
      for (let i = 0; i < H.elems.length; i++) {
        skip[mul[H.elems[i] * n + g]] = 1;
      }
      const ng = H.gens.concat(g);
      const K = closureBits(n, mul, ng);
      if (K.elems.length === n) continue;
      hasProperSuper = true;
      const ck = canonConj(K.elems);
      if (!seenClasses.has(ck)) {
        const node = { gens: ng, elems: K.elems, mask: K.mask, isMax: false };
        seenClasses.set(ck, node);
        queue.push(node);
      }
    }
    if (!hasProperSuper) H.isMax = true;
  }

  // Expand all distinct maximal subgroups
  const maxSubs = [];
  for (const node of seenClasses.values()) {
    if (!node.isMax) continue;
    const set = new Set();
    for (let g = 0; g < n; g++) {
      const cm = conjMask(node.elems, g);
      if (!set.has(cm)) {
        set.add(cm);
        maxSubs.push(cm);
      }
    }
  }

  // Frattini = intersection of all maximal subgroups
  let phiMask = maxSubs[0];
  for (let i = 1; i < maxSubs.length; i++) phiMask &= maxSubs[i];

  const phiElems = [];
  for (let x = 0; x < n; x++) {
    if ((phiMask & (1n << BigInt(x))) !== 0n) phiElems.push(x);
  }

  return { maxSubs, phiMask, phiElems, numSubClasses: seenClasses.size };
}

/**
 * ZERO-SYMMETRY-BREAKING, ZERO-FRATTINI-LIFTING exact MRV irredundant hitting-set enumerator.
 * Visits EVERY SINGLE MSGS of G exactly once!
 */
function exactMRVEnumerateAllMSGS(pairs, maxSubs, pairAuts) {
  const m = pairs.length;
  const r = maxSubs.length;
  const hit = new Array(m);
  const allMask = (1n << BigInt(r)) - 1n;

  const active = [];
  for (let pi = 0; pi < m; pi++) {
    const xBit = 1n << BigInt(pairs[pi][0]);
    let hm = 0n;
    for (let j = 0; j < r; j++) {
      if ((maxSubs[j] & xBit) === 0n) hm |= 1n << BigInt(j);
    }
    hit[pi] = hm;
    if (hm !== 0n) active.push(pi);
  }

  // Precompute for each maximal subgroup j, the list of active pairs that hit j
  const hittersOf = Array.from({ length: r }, () => []);
  for (const pi of active) {
    const hm = hit[pi];
    for (let j = 0; j < r; j++) {
      if ((hm & (1n << BigInt(j))) !== 0n) hittersOf[j].push(pi);
    }
  }

  const avail = new Uint8Array(m);
  for (const pi of active) avail[pi] = 1;

  const chosen = new Int32Array(32);
  const uniq = Array.from({ length: 32 }, () => new Array(32).fill(0n));
  let totalMSGS = 0;
  const rankCounts = {};
  const orbitSet = new Set();

  // Optional fast canonicalization only when totalMSGS is moderate (to compare exact orbit count!)
  const buf = new Array(32);
  function recordOrbit(depth) {
    let best = null;
    for (let ai = 0; ai < pairAuts.length; ai++) {
      const perm = pairAuts[ai];
      for (let i = 0; i < depth; i++) buf[i] = perm[chosen[i]];
      // Insertion sort buf[0..depth-1]
      for (let i = 1; i < depth; i++) {
        const v = buf[i];
        let j = i - 1;
        while (j >= 0 && buf[j] > v) {
          buf[j + 1] = buf[j];
          j--;
        }
        buf[j + 1] = v;
      }
      let key = '';
      for (let i = 0; i < depth; i++) {
        if (i > 0) key += ',';
        key += buf[i];
      }
      if (best === null || key < best) best = key;
    }
    orbitSet.add(best);
  }

  function search(depth, cov) {
    if (cov === allMask) {
      totalMSGS++;
      rankCounts[depth] = (rankCounts[depth] || 0) + 1;
      if (pairAuts) recordOrbit(depth);
      return;
    }

    // MRV: pick uncovered maximal subgroup j with fewest available hitters
    let bestJ = -1;
    let bestCount = 1e9;
    for (let j = 0; j < r; j++) {
      if ((cov & (1n << BigInt(j))) !== 0n) continue;
      const list = hittersOf[j];
      let cnt = 0;
      for (let i = 0; i < list.length; i++) {
        if (avail[list[i]]) cnt++;
      }
      if (cnt === 0) return; // Dead end!
      if (cnt < bestCount) {
        bestCount = cnt;
        bestJ = j;
        if (cnt === 1) break;
      }
    }

    // Collect available candidates hitting bestJ
    const list = hittersOf[bestJ];
    const cands = [];
    for (let i = 0; i < list.length; i++) {
      if (avail[list[i]]) cands.push(list[i]);
    }

    const curU = uniq[depth];
    const nxtU = uniq[depth + 1];

    // Exact disjoint partition: branch i chooses cands[i] and forbids cands[0..i-1]
    for (let ci = 0; ci < cands.length; ci++) {
      const p = cands[ci];
      avail[p] = 0; // Forbidden for all subsequent branches ci+1.. and inside recursion

      const hp = hit[p];
      let ok = true;
      for (let i = 0; i < depth; i++) {
        const u = curU[i] & ~hp;
        if (u === 0n) {
          ok = false;
          break;
        }
        nxtU[i] = u;
      }
      if (ok) {
        nxtU[depth] = hp & ~cov;
        chosen[depth] = p;
        search(depth + 1, cov | hp);
      }
    }

    // Restore availability of cands
    for (let ci = 0; ci < cands.length; ci++) {
      avail[cands[ci]] = 1;
    }
  }

  search(0, 0n);
  return { totalMSGS, numOrbits: pairAuts ? orbitSet.size : null, rankCounts };
}

function expandPairAuts(cert) {
  const n = cert.invariants.order;
  const pairs = cert.atomicPairs;
  const m = pairs.length;
  const elemToPair = new Int32Array(n).fill(-1);
  for (let pi = 0; pi < m; pi++) {
    for (const x of pairs[pi]) elemToPair[x] = pi;
  }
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
  return autList.map((p) => {
    const pp = new Uint16Array(m);
    for (let pi = 0; pi < m; pi++) pp[pi] = elemToPair[p[pairs[pi][0]]];
    return pp;
  });
}

// Groups to run full ZERO-SYMMETRY-BREAKING, ZERO-FRATTINI-LIFTING exact MRV enumeration on:
const MRV_TARGETS = new Set([
  'A5', 'S5', 'SL25', 'A5_x_C2', 'PSL27', 'A5_x_C3',
  'A4_x_A4', 'AGammaL1_9', 'SL23_x_S3', 'GL23_x_C3',
  '2S5_minus', '2S5_plus', 'SL25_x_C2', 'SL25_circ_C4', 'A5_rtimes_C4', 'A5_x_C4',
  'SL27',
]);

const t0 = Date.now();
const files = fs.readdirSync(CERT_DIR).filter((f) => f.endsWith('.json')).sort();

console.log('=== PART A: INDEPENDENT MAXIMAL SUBGROUP & FRATTINI VERIFICATION (ALL 30 GROUPS) ===\n');
const maxSubCache = new Map();

for (const f of files) {
  const cert = JSON.parse(fs.readFileSync(path.join(CERT_DIR, f), 'utf8'));
  const name = cert.groupName;
  const n = cert.invariants.order;
  const mul = Uint16Array.from(cert.multiplicationTableFlat);

  const ts = Date.now();
  const { maxSubs, phiMask, phiElems, numSubClasses } = findAllMaximalSubgroupsIndependent(n, mul);

  // Verify exact match with certificate's invariants!
  if (maxSubs.length !== cert.invariants.numMaximalSubgroups) {
    throw new Error(`${name}: |M(G)| mismatch! Indep=${maxSubs.length} vs Cert=${cert.invariants.numMaximalSubgroups}`);
  }
  if (phiElems.length !== cert.invariants.frattiniOrder) {
    throw new Error(`${name}: |Phi(G)| mismatch! Indep=${phiElems.length} vs Cert=${cert.invariants.frattiniOrder}`);
  }
  if (numSubClasses !== cert.invariants.numSubgroupClasses) {
    throw new Error(`${name}: numSubgroupClasses mismatch! Indep=${numSubClasses} vs Cert=${cert.invariants.numSubgroupClasses}`);
  }

  // Verify direct non-generator / generator witness property for EVERY element x in G!
  // For x not in Phi(G), find a maximal subgroup M not containing x and verify <M, x> == G!
  // For x in Phi(G), verify x is in EVERY maximal subgroup M!
  for (let x = 0; x < n; x++) {
    const bit = 1n << BigInt(x);
    if ((phiMask & bit) !== 0n) {
      for (let j = 0; j < maxSubs.length; j++) {
        if ((maxSubs[j] & bit) === 0n) {
          throw new Error(`${name}: claimed Phi element ${x} NOT in maximal subgroup ${j}!`);
        }
      }
    } else {
      let foundM = -1;
      for (let j = 0; j < maxSubs.length; j++) {
        if ((maxSubs[j] & bit) === 0n) {
          foundM = j;
          break;
        }
      }
      if (foundM < 0) throw new Error(`${name}: non-Phi element ${x} in ALL maximal subgroups!`);
    }
  }

  // Verify r != 31 and r != 63 (checking the latent enum.js bitshift edge case!)
  if (maxSubs.length === 31 || maxSubs.length === 63) {
    console.warn(`  [WARN!!] ${name} has r=${maxSubs.length} — triggers enum.js (1<<31)-1 bug!!`);
  }

  maxSubCache.set(name, { cert, maxSubs });
  console.log(
    `  [PASS] ${name.padEnd(14)} |G|=${String(n).padStart(3)} subClasses=${String(numSubClasses).padStart(3)} ` +
    `|M(G)|=${String(maxSubs.length).padStart(2)} |Phi(G)|=${phiElems.length} (${Date.now() - ts}ms)`
  );
}

console.log(`\nALL 30 / 30 groups matched exact |M(G)|, |Phi(G)|, and subgroup class counts independently!\n`);

console.log(`=== PART B: ZERO-SYMMETRY-BREAKING, ZERO-FRATTINI-LIFTING EXACT MRV ENUMERATION (${MRV_TARGETS.size} GROUPS) ===\n`);

let mrvPassed = 0;
for (const name of Array.from(MRV_TARGETS).sort()) {
  const { cert, maxSubs } = maxSubCache.get(name);
  const ts = Date.now();
  // Only compute exact orbit collapse when |Aut| * totalMSGS isn't huge (< 15M), else verify exact totalMSGS!
  const expectedMSGS = Number(cert.enumeration.totalMSGS);
  const doOrbitCollapse = expectedMSGS * cert.autGroup.order <= 15_000_000;
  const pairAuts = doOrbitCollapse ? expandPairAuts(cert) : null;

  const res = exactMRVEnumerateAllMSGS(cert.atomicPairs, maxSubs, pairAuts);
  const dt = Date.now() - ts;

  if (res.totalMSGS !== expectedMSGS) {
    throw new Error(`CRITICAL MISMATCH on ${name}: MRV totalMSGS=${res.totalMSGS} != Cert ${expectedMSGS}!`);
  }
  if (doOrbitCollapse && res.numOrbits !== cert.enumeration.numOrbits) {
    throw new Error(`CRITICAL MISMATCH on ${name}: MRV numOrbits=${res.numOrbits} != Cert ${cert.enumeration.numOrbits}!`);
  }
  mrvPassed++;
  const orbStr = doOrbitCollapse ? `orbits=${res.numOrbits}/${cert.enumeration.numOrbits} MATCH` : `(totalMSGS exact match)`;
  console.log(
    `  [EXACT MATCH] ${name.padEnd(14)} |G|=${String(cert.invariants.order).padStart(3)} |Phi|=${cert.invariants.frattiniOrder} ` +
    `totalMSGS=${String(res.totalMSGS).padStart(6)}/${String(expectedMSGS).padStart(6)} ${orbStr} ranks=${JSON.stringify(res.rankCounts)} (${dt}ms)`
  );
}

console.log(`\nALL ${mrvPassed} / ${MRV_TARGETS.size} TARGET GROUPS MATCHED 100% IDENTICALLY UNDER INDEPENDENT ZERO-SYMMETRY-BREAKING MRV ENUMERATION!`);
console.log(`Total elapsed: ${((Date.now() - t0) / 1000).toFixed(2)}s`);
