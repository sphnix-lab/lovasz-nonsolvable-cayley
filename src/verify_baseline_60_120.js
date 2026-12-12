'use strict';

const { buildA5, buildS5, buildSL2p } = require('./constructors');
const { computeAutGroup } = require('./aut');
const { enumerateMSGSDirect, enumerateMSGSFrattini } = require('./enum');
const { runGroupVerification } = require('./verify_group');

function canonicalizeSetUnderAut(pairAuts, pairIds) {
  let best = null;
  const k = pairIds.length;
  for (let ai = 0; ai < pairAuts.length; ai++) {
    const perm = pairAuts[ai];
    const img = new Array(k);
    for (let i = 0; i < k; i++) img[i] = perm[pairIds[i]];
    img.sort((a, b) => a - b);
    const key = img.join(',');
    if (best === null || key < best) best = key;
  }
  return best;
}

console.log('=== PHASE 1: VALIDATION ON A_5 (60), S_5 (120), SL(2,5) (120) ===\n');

for (const G of [buildA5(), buildS5(), buildSL2p('SL25', 5)]) {
  const { cert, certPath } = runGroupVerification(G);
  const inv = cert.invariants;
  const en = cert.enumeration;
  const hv = cert.hamiltonianVerification;
  console.log(`[${G.name}] |G|=${inv.order}, |Z|=${inv.centerOrder}, |G'|=${inv.derivedOrder}, |Phi|=${inv.frattiniOrder}, |Aut|=${cert.autGroup.order}`);
  console.log(`  MaxSubs=${inv.numMaximalSubgroups}, Pairs=${inv.numPairs}, Method=${en.method}`);
  console.log(`  Orbits=${en.numOrbits}, TotalMSGS=${en.totalMSGS}, RankDist=${JSON.stringify(en.rankDistribution)}, DegDist=${JSON.stringify(en.degreeDistribution)}`);
  console.log(`  AllHamiltonian=${hv.allHamiltonian} (${hv.verifiedOrbits}/${en.numOrbits}), Time=${hv.timingsMs.total}ms (inv=${hv.timingsMs.invariants}, aut=${hv.timingsMs.autGroup}, enum=${hv.timingsMs.enumeration}, ham=${hv.timingsMs.hamiltonian})`);
  console.log(`  Saved: ${certPath}\n`);
}

// Explicit cross-validation: Direct vs Frattini-Lifted on SL(2, 5)
console.log('--- Cross-validating Direct vs Frattini-Lifted enumeration on SL(2,5) ---');
const SL25 = buildSL2p('SL25', 5);
const autSL25 = computeAutGroup(SL25);
const t1 = Date.now();
const direct = enumerateMSGSDirect(SL25, autSL25.pairAuts);
const t2 = Date.now();
const lifted = enumerateMSGSFrattini(SL25, autSL25);
const t3 = Date.now();

console.log(`Direct:   orbits=${direct.numOrbits}, totalMSGS=${direct.totalMSGS}, time=${t2 - t1}ms`);
console.log(`Frattini: orbits=${lifted.numOrbits}, totalMSGS=${lifted.totalMSGS}, time=${t3 - t2}ms`);

if (direct.numOrbits !== lifted.numOrbits || direct.totalMSGS !== lifted.totalMSGS) {
  throw new Error('MISMATCH between Direct and Frattini-Lifted on SL(2,5)!');
}

// Check exact 1-to-1 orbit bijection!
const directSet = new Set(direct.reps.map((r) => canonicalizeSetUnderAut(autSL25.pairAuts, r.pairs)));
const liftedSet = new Set(lifted.reps.map((r) => canonicalizeSetUnderAut(autSL25.pairAuts, r.pairs)));
if (directSet.size !== direct.numOrbits || liftedSet.size !== lifted.numOrbits) {
  throw new Error('Duplicate orbits detected!');
}
for (const k of directSet) {
  if (!liftedSet.has(k)) throw new Error(`Orbit ${k} in direct missing from lifted!`);
}
console.log('PASS: Exact 1-to-1 orbit bijection between Direct and Frattini-Lifted enumeration on SL(2,5) verified!\n');
