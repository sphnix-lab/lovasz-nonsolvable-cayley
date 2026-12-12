'use strict';

/**
 * Cross-validates Direct vs Frattini-Lifted enumeration on EVERY Frattini-nontrivial group
 * across all phases (11 groups total: SL25, 6 of order 240, 2 of order 144, SL27, SL25_x_C3).
 */

const {
  buildSL2p,
  buildAllOrder240NonSolvable,
  buildOrder144Groups,
  buildSL27,
  buildOrder360OtherNonSolvable,
} = require('./constructors');
const { computeAutGroup } = require('./aut');
const { enumerateMSGSDirect, enumerateMSGSFrattini } = require('./enum');

const allGroups = [
  buildSL2p('SL25', 5),
  ...buildAllOrder240NonSolvable(),
  ...buildOrder144Groups(),
  buildSL27(),
  ...buildOrder360OtherNonSolvable(),
];

console.log('=== DIRECT vs FRATTINI-LIFTED CROSS-VALIDATION ON ALL |Phi(G)| > 1 GROUPS ===\n');
let checked = 0;

for (const G of allGroups) {
  const sub = G.computeSubgroupStructure();
  if (sub.frattini.length <= 1) continue;
  const aut = computeAutGroup(G);
  const t0 = Date.now();
  const dir = enumerateMSGSDirect(G, aut.pairAuts);
  const t1 = Date.now();
  const frat = enumerateMSGSFrattini(G, aut);
  const t2 = Date.now();

  if (dir.numOrbits !== frat.numOrbits || dir.totalMSGS !== frat.totalMSGS) {
    throw new Error(`MISMATCH on ${G.name}: direct=(${dir.numOrbits},${dir.totalMSGS}) vs frat=(${frat.numOrbits},${frat.totalMSGS})`);
  }
  checked++;
  console.log(`  [MATCH] ${G.name.padEnd(14)} |G|=${G.n} |Phi|=${sub.frattini.length} | orbits=${dir.numOrbits}, totalMSGS=${dir.totalMSGS} (direct=${t1 - t0}ms, frat=${t2 - t1}ms)`);
}

console.log(`\nALL ${checked} Frattini-nontrivial groups matched 100% identically between Direct and Frattini-Lifted enumeration!`);
