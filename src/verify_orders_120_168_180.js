'use strict';

const { directProduct, cyclicGroup } = require('./group');
const { buildA5, buildPSL27 } = require('./constructors');
const { runGroupVerification } = require('./verify_group');

const A5 = buildA5();
const extras = [
  directProduct('A5_x_C2', A5, cyclicGroup(2)),
  buildPSL27(),
  directProduct('A5_x_C3', A5, cyclicGroup(3)),
];

for (const G of extras) {
  const { cert, certPath } = runGroupVerification(G);
  const inv = cert.invariants;
  const en = cert.enumeration;
  const hv = cert.hamiltonianVerification;
  console.log(`[${G.name}] |G|=${inv.order}, |Z|=${inv.centerOrder}, |G'|=${inv.derivedOrder}, |Phi|=${inv.frattiniOrder}, |Aut|=${cert.autGroup.order}, MaxSubs=${inv.numMaximalSubgroups}, Orbits=${en.numOrbits}, TotalMSGS=${en.totalMSGS}, AllHam=${hv.allHamiltonian} (${hv.timingsMs.total}ms) -> ${certPath}`);
}
