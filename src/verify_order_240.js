'use strict';

const { buildAllOrder240NonSolvable } = require('./constructors');
const { computeAutGroup } = require('./aut');
const { enumerateMSGSDirect, enumerateMSGSFrattini } = require('./enum');
const { runGroupVerification } = require('./verify_group');

console.log('=== PHASE 2: ALL 8 NON-SOLVABLE GROUPS OF ORDER 240 ===\n');

const groups = buildAllOrder240NonSolvable();

// 1. Verify order = 240 and pairwise non-isomorphism via invariant fingerprints
const fingerprints = new Map();
for (const G of groups) {
  if (G.n !== 240) throw new Error(`${G.name} has order ${G.n} != 240!`);
  const inv = G.invariantsSummary();
  const fp = JSON.stringify({
    Z: inv.centerOrder,
    D: inv.derivedOrder,
    Phi: inv.frattiniOrder,
    ord: inv.orderDist,
    cls: inv.conjClassSizes,
  });
  if (fingerprints.has(fp)) {
    throw new Error(`Isomorphic duplicate detected: ${G.name} and ${fingerprints.get(fp)}!`);
  }
  fingerprints.set(fp, G.name);
}
console.log(`Verified all ${groups.length} groups have order 240 and pairwise distinct structural invariants!\n`);

// 2. Cross-validate Direct vs Frattini-Lifted on A5_x_C4 (order 240, |Phi|=2)
{
  const G = groups[0]; // A5_x_C4
  const aut = computeAutGroup(G);
  const t0 = Date.now();
  const dir = enumerateMSGSDirect(G, aut.pairAuts);
  const t1 = Date.now();
  const frat = enumerateMSGSFrattini(G, aut);
  const t2 = Date.now();
  console.log(`[Cross-check ${G.name}] Direct: orbits=${dir.numOrbits}, total=${dir.totalMSGS} (${t1 - t0}ms) | Frattini: orbits=${frat.numOrbits}, total=${frat.totalMSGS} (${t2 - t1}ms)`);
  if (dir.numOrbits !== frat.numOrbits || dir.totalMSGS !== frat.totalMSGS) {
    throw new Error(`MISMATCH on ${G.name}!`);
  }
  console.log('PASS: Exact match on order-240 group A5_x_C4!\n');
}

// 3. Exhaustively verify ALL 8 groups!
const summaries = [];
for (const G of groups) {
  console.log(`--- Processing ${G.name} (|G|=${G.n}) ---`);
  const { cert, certPath } = runGroupVerification(G);
  const inv = cert.invariants;
  const en = cert.enumeration;
  const hv = cert.hamiltonianVerification;
  console.log(`  |Z|=${inv.centerOrder}, |G'|=${inv.derivedOrder}, |Phi|=${inv.frattiniOrder}, |Aut|=${cert.autGroup.order}, MaxSubs=${inv.numMaximalSubgroups}, Pairs=${inv.numPairs}`);
  console.log(`  OrderDist=${JSON.stringify(inv.orderDist)}`);
  console.log(`  Method=${en.method}, Orbits=${en.numOrbits}, TotalMSGS=${en.totalMSGS}`);
  console.log(`  RankDist=${JSON.stringify(en.rankDistribution)}, DegDist=${JSON.stringify(en.degreeDistribution)}`);
  console.log(`  AllHamiltonian=${hv.allHamiltonian} (${hv.verifiedOrbits}/${en.numOrbits}), Time=${hv.timingsMs.total}ms (inv=${hv.timingsMs.invariants}, aut=${hv.timingsMs.autGroup}, enum=${hv.timingsMs.enumeration}, ham=${hv.timingsMs.hamiltonian})`);
  console.log(`  Cert: ${certPath}\n`);
  summaries.push({
    name: G.name,
    order: inv.order,
    Z: inv.centerOrder,
    derived: inv.derivedOrder,
    phi: inv.frattiniOrder,
    aut: cert.autGroup.order,
    maxSubs: inv.numMaximalSubgroups,
    orbits: en.numOrbits,
    totalMSGS: en.totalMSGS,
    minDeg: en.minDegree,
    maxDeg: en.maxDegree,
    maxRank: en.maxRank,
    allHam: hv.allHamiltonian,
    ms: hv.timingsMs.total,
  });
}

console.log('=== PHASE 2 SUMMARY ===');
console.table(summaries);
