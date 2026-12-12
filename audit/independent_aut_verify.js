'use strict';

/**
 * 100% INDEPENDENT Full Aut(G) Completeness Verifier (zero code shared with src/).
 * Uses ONLY elementary order + conjugacy-class-size invariants (no derived/Frattini/root invariants)
 * to independently compute the exact order of Aut(G) on key frontier groups and verify
 * that no automorphism was missed in the certificates.
 */

const fs = require('fs');
const path = require('path');

const CERT_DIR = path.join(__dirname, '..', 'certificates');

function closure(n, mul, gens) {
  const vis = new Uint8Array(n);
  vis[0] = 1;
  const q = [0];
  for (let h = 0; h < q.length; h++) {
    const base = q[h] * n;
    for (let i = 0; i < gens.length; i++) {
      const y = mul[base + gens[i]];
      if (!vis[y]) {
        vis[y] = 1;
        q.push(y);
      }
    }
  }
  return q;
}

function countAllAutomorphismsIndependent(n, mul) {
  const inv = new Uint16Array(n);
  for (let a = 0; a < n; a++) {
    for (let b = 0; b < n; b++) {
      if (mul[a * n + b] === 0) { inv[a] = b; break; }
    }
  }

  // Only elementary Aut-invariants: element order and conjugacy class size!
  const ord = new Uint16Array(n);
  for (let x = 0; x < n; x++) {
    let cur = x, k = 1;
    while (cur !== 0) { cur = mul[cur * n + x]; k++; }
    ord[x] = k;
  }
  const ccSize = new Uint16Array(n);
  const vis = new Uint8Array(n);
  for (let x = 0; x < n; x++) {
    if (vis[x]) continue;
    const s = new Set();
    for (let g = 0; g < n; g++) s.add(mul[mul[g * n + x] * n + inv[g]]);
    for (const c of s) { vis[c] = 1; ccSize[c] = s.size; }
  }

  const buckets = new Map();
  for (let x = 1; x < n; x++) {
    const key = `${ord[x]}:${ccSize[x]}`;
    if (!buckets.has(key)) buckets.set(key, []);
    buckets.get(key).push(x);
  }
  const getBucket = (x) => buckets.get(`${ord[x]}:${ccSize[x]}`);

  // Find a 2- or 3-element generating set minimizing bucket size product
  let bestGens = null;
  let bestCost = Infinity;
  const reps = Array.from(buckets.values()).map((arr) => ({ x: arr[0], sz: arr.length }));
  reps.sort((a, b) => a.sz - b.sz);

  for (let i = 0; i < reps.length; i++) {
    const g1 = reps[i].x;
    const c1 = reps[i].sz;
    if (c1 * reps[0].sz >= bestCost) break;
    for (let g2 = 1; g2 < n; g2++) {
      const c2 = getBucket(g2).length;
      if (c1 * c2 >= bestCost) continue;
      if (closure(n, mul, [g1, g2]).length === n) {
        bestCost = c1 * c2;
        bestGens = [g1, g2];
      }
    }
  }
  if (!bestGens) {
    // 3-generator greedy fallback (e.g. for A5 x C2 x C2 or S4 x S3 if 2-gen fails)
    const gens = [];
    let cur = new Set([0]);
    while (cur.size < n) {
      let pick = -1, bestSz = Infinity;
      for (let x = 1; x < n; x++) {
        if (cur.has(x)) continue;
        const sz = getBucket(x).length;
        if (sz < bestSz) { bestSz = sz; pick = x; }
      }
      gens.push(pick);
      cur = new Set(closure(n, mul, gens));
    }
    bestGens = gens;
  }

  // Build word-representation BFS tree on the full group from bestGens
  const d = bestGens.length;
  const parent = new Int32Array(n).fill(-1);
  const edge = new Int8Array(n).fill(-1);
  const order = [0];
  const seen = new Uint8Array(n);
  seen[0] = 1;
  for (let h = 0; h < order.length; h++) {
    const x = order[h];
    const xb = x * n;
    for (let j = 0; j < d; j++) {
      const y = mul[xb + bestGens[j]];
      if (!seen[y]) {
        seen[y] = 1;
        parent[y] = x;
        edge[y] = j;
        order.push(y);
      }
    }
  }
  if (order.length !== n) throw new Error('Generators failed');

  // Prefix subgroup BFS levels for fast pruning
  const cands = bestGens.map((g) => getBucket(g));
  const chosen = new Int32Array(d);
  const phi = new Int32Array(n);
  const used = new Uint8Array(n);
  let autCount = 0;

  function testFullTuple() {
    phi.fill(-1);
    used.fill(0);
    phi[0] = 0;
    used[0] = 1;
    for (let i = 1; i < n; i++) {
      const y = order[i];
      const img = mul[phi[parent[y]] * n + chosen[edge[y]]];
      if (used[img]) return;
      phi[y] = img;
      used[img] = 1;
    }
    // Check full homomorphism on generators (which implies full homomorphism on G!)
    for (let x = 0; x < n; x++) {
      const xb = x * n;
      const pxb = phi[x] * n;
      for (let j = 0; j < d; j++) {
        if (phi[mul[xb + bestGens[j]]] !== mul[pxb + chosen[j]]) return;
      }
    }
    autCount++;
  }

  function dfs(k) {
    if (k === d) {
      testFullTuple();
      return;
    }
    const list = cands[k];
    for (let i = 0; i < list.length; i++) {
      const hk = list[i];
      // Elementary order compatibility with previous generators
      let ok = true;
      for (let j = 0; j < k; j++) {
        if (ord[mul[chosen[j] * n + hk]] !== ord[mul[bestGens[j] * n + bestGens[k]]]) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      chosen[k] = hk;
      dfs(k + 1);
    }
  }

  dfs(0);
  return { autCount, genRank: d, searchSpace: cands.reduce((a, b) => a * b.length, 1) };
}

const TARGETS = [
  'A4_x_A4', 'AGammaL1_9', 'GL23_x_C3', 'SL23_x_S3', 'S4_x_S3',
  '2S5_plus', '2S5_minus', 'SL25_circ_C4', 'A5_rtimes_C4', 'SL25_x_C2',
  'C3_rtimes_S5', 'A6', 'PGL27', 'SL27',
];

console.log(`=== INDEPENDENT FULL Aut(G) COMPLETENESS CHECK (${TARGETS.length} KEY FRONTIER GROUPS) ===\n`);
for (const name of TARGETS) {
  const cert = JSON.parse(fs.readFileSync(path.join(CERT_DIR, `${name}.json`), 'utf8'));
  const ts = Date.now();
  const res = countAllAutomorphismsIndependent(cert.invariants.order, Uint16Array.from(cert.multiplicationTableFlat));
  const dt = Date.now() - ts;
  if (res.autCount !== cert.autGroup.order) {
    throw new Error(`Aut(G) MISMATCH on ${name}: independent=${res.autCount} != cert=${cert.autGroup.order}!`);
  }
  console.log(
    `  [EXACT MATCH] ${name.padEnd(14)} |Aut(G)|=${String(res.autCount).padStart(4)} (cert=${cert.autGroup.order}) ` +
    `genRank=${res.genRank} rawSpace=${res.searchSpace} (${dt}ms)`
  );
}
console.log(`\nALL ${TARGETS.length}/${TARGETS.length} FRONTIER GROUPS MATCHED EXACT |Aut(G)| INDEPENDENTLY!`);
