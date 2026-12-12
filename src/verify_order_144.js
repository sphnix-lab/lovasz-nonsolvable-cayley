'use strict';

const { buildOrder144Groups } = require('./constructors');
const { computeAutGroup } = require('./aut');
const { enumerateMSGSDirect, enumerateMSGSFrattini } = require('./enum');
const { runGroupVerification } = require('./verify_group');

console.log('=== PHASE 3: OPEN-FRONTIER NON-ABELIAN NON-p-GROUPS OF ORDER 144 ===\n');

const groups = buildOrder144Groups();
const summaries = [];

for (const G of groups) {
  if (G.n !== 144) throw new Error(`${G.name} has order ${G.n} != 144!`);
  console.log(`--- Processing ${G.name} (|G|=${G.n}) ---`);

  // If |Phi(G)| > 1, cross-check direct vs Frattini-lifted first
  const inv0 = G.invariantsSummary();
  if (inv0.frattiniOrder > 1) {
    const aut = computeAutGroup(G);
    const dir = enumerateMSGSDirect(G, aut.pairAuts);
    const frat = enumerateMSGSFrattini(G, aut);
    console.log(`  [Cross-check Direct vs Frattini] Direct: orbits=${dir.numOrbits}, total=${dir.totalMSGS} | Frattini: orbits=${frat.numOrbits}, total=${frat.totalMSGS}`);
    if (dir.numOrbits !== frat.numOrbits || dir.totalMSGS !== frat.totalMSGS) {
      throw new Error(`Direct vs Frattini MISMATCH on ${G.name}!`);
    }
  }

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

console.log('=== PHASE 3 SUMMARY ===');
console.table(summaries);
