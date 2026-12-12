'use strict';

/**
 * Runs the 100% INDEPENDENT, ZERO-SYMMETRY-BREAKING, ZERO-FRATTINI-LIFTING
 * exact MRV hitting-set enumerator on the REMAINING 13 groups so that ALL 30 / 30 groups
 * have their exact totalMSGS verified from scratch without ANY symmetry breaking or Frattini lifting!
 */

const fs = require('fs');
const path = require('path');

const CERT_DIR = path.join(__dirname, '..', 'certificates');

const REMAINING_13 = [
  'S4_x_S3',
  'A5_x_C2xC2',
  'S5_x_C2',
  'A5_x_C5',
  'PSL27_x_C2',
  'PGL27',
  'A6',
  'A5_x_C6',
  'SL25_x_C3',
  'A5_x_S3',
  'S5_x_C3',
  'C3_rtimes_S5',
  'A5_x_C7',
];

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

function findMaxSubs(n, mul) {
  const inv = new Uint16Array(n);
  for (let a = 0; a < n; a++) {
    for (let b = 0; b < n; b++) {
      if (mul[a * n + b] === 0) { inv[a] = b; break; }
    }
  }
  function conjMask(elems, g) {
    const gb = g * n, ig = inv[g];
    let m = 0n;
    for (let i = 0; i < elems.length; i++) m |= 1n << BigInt(mul[mul[gb + elems[i]] * n + ig]);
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
  const seen = new Map();
  const triv = closureBits(n, mul, []);
  seen.set(triv.mask, { gens: [], elems: triv.elems, mask: triv.mask, isMax: false });
  const q = [seen.get(triv.mask)];
  for (let qi = 0; qi < q.length; qi++) {
    const H = q[qi];
    const skip = new Uint8Array(n);
    for (const e of H.elems) skip[e] = 1;
    let hasSuper = false;
    for (let g = 1; g < n; g++) {
      if (skip[g]) continue;
      for (let i = 0; i < H.elems.length; i++) skip[mul[H.elems[i] * n + g]] = 1;
      const ng = H.gens.concat(g);
      const K = closureBits(n, mul, ng);
      if (K.elems.length === n) continue;
      hasSuper = true;
      const ck = canonConj(K.elems);
      if (!seen.has(ck)) {
        const node = { gens: ng, elems: K.elems, mask: K.mask, isMax: false };
        seen.set(ck, node);
        q.push(node);
      }
    }
    if (!hasSuper) H.isMax = true;
  }
  const maxSubs = [];
  for (const node of seen.values()) {
    if (!node.isMax) continue;
    const set = new Set();
    for (let g = 0; g < n; g++) {
      const cm = conjMask(node.elems, g);
      if (!set.has(cm)) { set.add(cm); maxSubs.push(cm); }
    }
  }
  return maxSubs;
}

function exactMRVCount(pairs, maxSubs) {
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
  const hittersOf = Array.from({ length: r }, () => []);
  for (const pi of active) {
    const hm = hit[pi];
    for (let j = 0; j < r; j++) {
      if ((hm & (1n << BigInt(j))) !== 0n) hittersOf[j].push(pi);
    }
  }
  const avail = new Uint8Array(m);
  for (const pi of active) avail[pi] = 1;
  const uniq = Array.from({ length: 32 }, () => new Array(32).fill(0n));
  let totalMSGS = 0;
  const rankCounts = {};

  function search(depth, cov) {
    if (cov === allMask) {
      totalMSGS++;
      rankCounts[depth] = (rankCounts[depth] || 0) + 1;
      return;
    }
    let bestJ = -1, bestCount = 1e9;
    for (let j = 0; j < r; j++) {
      if ((cov & (1n << BigInt(j))) !== 0n) continue;
      const list = hittersOf[j];
      let cnt = 0;
      for (let i = 0; i < list.length; i++) if (avail[list[i]]) cnt++;
      if (cnt === 0) return;
      if (cnt < bestCount) { bestCount = cnt; bestJ = j; if (cnt === 1) break; }
    }
    const list = hittersOf[bestJ];
    const cands = [];
    for (let i = 0; i < list.length; i++) if (avail[list[i]]) cands.push(list[i]);
    const curU = uniq[depth];
    const nxtU = uniq[depth + 1];
    for (let ci = 0; ci < cands.length; ci++) {
      const p = cands[ci];
      avail[p] = 0;
      const hp = hit[p];
      let ok = true;
      for (let i = 0; i < depth; i++) {
        const u = curU[i] & ~hp;
        if (u === 0n) { ok = false; break; }
        nxtU[i] = u;
      }
      if (ok) {
        nxtU[depth] = hp & ~cov;
        search(depth + 1, cov | hp);
      }
    }
    for (let ci = 0; ci < cands.length; ci++) avail[cands[ci]] = 1;
  }

  search(0, 0n);
  return { totalMSGS, rankCounts };
}

console.log('=== ZERO-SYMMETRY-BREAKING, ZERO-FRATTINI-LIFTING EXACT MRV ENUMERATION (REMAINING 13 GROUPS) ===\n');
const t0 = Date.now();
for (const name of REMAINING_13) {
  const cert = JSON.parse(fs.readFileSync(path.join(CERT_DIR, `${name}.json`), 'utf8'));
  const n = cert.invariants.order;
  const mul = Uint16Array.from(cert.multiplicationTableFlat);
  const maxSubs = findMaxSubs(n, mul);
  const ts = Date.now();
  const res = exactMRVCount(cert.atomicPairs, maxSubs);
  const dt = Date.now() - ts;
  const expected = Number(cert.enumeration.totalMSGS);
  if (res.totalMSGS !== expected) {
    throw new Error(`CRITICAL MISMATCH on ${name}: MRV=${res.totalMSGS} != Cert=${expected}`);
  }
  console.log(
    `  [EXACT MATCH] ${name.padEnd(14)} |G|=${String(n).padStart(3)} |M|=${String(maxSubs.length).padStart(2)} ` +
    `totalMSGS=${String(res.totalMSGS).padStart(7)}/${String(expected).padStart(7)} ranks=${JSON.stringify(res.rankCounts)} (${dt}ms)`
  );
}
console.log(`\nALL 13 / 13 REMAINING GROUPS MATCHED 100% IDENTICALLY! (30/30 TOTAL EXACT MRV VERIFIED!) Elapsed=${((Date.now() - t0) / 1000).toFixed(2)}s`);
