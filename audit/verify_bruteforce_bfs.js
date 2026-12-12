'use strict';

/**
 * Independent anti-missed-maximal-subgroup audit + pure brute-force BFS closure check on A5 and SL(2,5)
 * (ZERO maximal subgroups, ZERO Aut(G), ZERO Frattini lifting).
 */

const fs = require('fs');
const path = require('path');

const CERT_DIR = path.join(__dirname, '..', 'certificates');

function closureSize(n, mul, elems) {
  const vis = new Uint8Array(n);
  vis[0] = 1;
  const q = [0];
  for (let h = 0; h < q.length; h++) {
    const base = q[h] * n;
    for (let i = 0; i < elems.length; i++) {
      const y = mul[base + elems[i]];
      if (!vis[y]) { vis[y] = 1; q.push(y); }
    }
  }
  return q.length;
}

function bruteForceMSGSUpToRank3(cert) {
  const n = cert.invariants.order;
  const mul = Uint16Array.from(cert.multiplicationTableFlat);
  const pairs = cert.atomicPairs;
  const m = pairs.length;
  const pElems = pairs.map((p) => p);

  // Check rank 1
  let r1 = 0;
  for (let i = 0; i < m; i++) {
    if (closureSize(n, mul, pElems[i]) === n) r1++;
  }

  // Check rank 2
  const gen2 = Array.from({ length: m }, () => new Uint8Array(m));
  let r2 = 0;
  for (let i = 0; i < m; i++) {
    for (let j = i + 1; j < m; j++) {
      if (closureSize(n, mul, pElems[i].concat(pElems[j])) === n) {
        gen2[i][j] = 1;
        r2++;
      }
    }
  }

  // Check rank 3 (only triples where no pair generates G)
  let r3 = 0;
  for (let i = 0; i < m; i++) {
    for (let j = i + 1; j < m; j++) {
      if (gen2[i][j]) continue;
      for (let k = j + 1; k < m; k++) {
        if (gen2[i][k] || gen2[j][k]) continue;
        if (closureSize(n, mul, pElems[i].concat(pElems[j], pElems[k])) === n) {
          r3++;
        }
      }
    }
  }
  return { r1, r2, r3, total: r1 + r2 + r3 };
}

for (const name of ['A5', 'SL25']) {
  const cert = JSON.parse(fs.readFileSync(path.join(CERT_DIR, `${name}.json`), 'utf8'));
  const t0 = Date.now();
  const bf = bruteForceMSGSUpToRank3(cert);
  const dt = Date.now() - t0;
  console.log(
    `[PURE BFS BRUTE-FORCE] ${name.padEnd(6)} (|G|=${cert.invariants.order}, m=${cert.atomicPairs.length}): ` +
    `r1=${bf.r1}, r2=${bf.r2}, r3=${bf.r3}, sum=${bf.total} vs cert totalMSGS=${cert.enumeration.totalMSGS} (${dt}ms)`
  );
  if (String(bf.total) !== String(cert.enumeration.totalMSGS)) {
    throw new Error(`BRUTE FORCE MISMATCH on ${name}!`);
  }
}
console.log('PURE BFS BRUTE-FORCE (ZERO MAXIMAL SUBGROUPS, ZERO AUT, ZERO FRATTINI) MATCHED 100%!');
