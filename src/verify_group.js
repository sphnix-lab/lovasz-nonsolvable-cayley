'use strict';

const fs = require('fs');
const path = require('path');
const { computeAutGroup } = require('./aut');
const {
  enumerateMSGSDirect,
  enumerateMSGSFrattini,
  verifyMSGSDirectly,
} = require('./enum');
const {
  pairIdsToElements,
  findHamiltonianCycle,
  verifyHamiltonianCycle,
} = require('./hamiltonian');

function serializeCertificateCompact(cert) {
  // Pretty-print top-level metadata, keep large arrays compact on single lines
  const lines = ['{'];
  lines.push(`  "schema": ${JSON.stringify(cert.schema)},`);
  lines.push(`  "groupName": ${JSON.stringify(cert.groupName)},`);
  lines.push(`  "verificationMode": ${JSON.stringify(cert.verificationMode)},`);
  lines.push(`  "invariants": ${JSON.stringify(cert.invariants)},`);
  lines.push(`  "autGroup": {`);
  lines.push(`    "order": ${cert.autGroup.order},`);
  lines.push(`    "generators": [`);
  for (let i = 0; i < cert.autGroup.generators.length; i++) {
    const comma = i + 1 < cert.autGroup.generators.length ? ',' : '';
    lines.push(`      ${JSON.stringify(cert.autGroup.generators[i])}${comma}`);
  }
  lines.push(`    ]`);
  lines.push(`  },`);
  lines.push(`  "atomicPairs": ${JSON.stringify(cert.atomicPairs)},`);
  lines.push(`  "multiplicationTableFlat": ${JSON.stringify(cert.multiplicationTableFlat)},`);
  lines.push(`  "enumeration": ${JSON.stringify(cert.enumeration)},`);
  lines.push(`  "hamiltonianVerification": ${JSON.stringify(cert.hamiltonianVerification)},`);
  lines.push(`  "orbits": [`);
  for (let i = 0; i < cert.orbits.length; i++) {
    const comma = i + 1 < cert.orbits.length ? ',' : '';
    lines.push(`    ${JSON.stringify(cert.orbits[i])}${comma}`);
  }
  lines.push(`  ]`);
  lines.push('}');
  return lines.join('\n') + '\n';
}

function runGroupVerification(G, options = {}) {
  const t0 = Date.now();
  const mode = options.maxRank ? `TARGETED_MAX_RANK_${options.maxRank}` : 'EXHAUSTIVE';
  const useFrattini = options.forceDirect ? false : true;
  const certDir = options.certDir || path.join(__dirname, '..', 'certificates');

  const inv = G.invariantsSummary();
  const tInv = Date.now();
  const aut = computeAutGroup(G);
  const tAut = Date.now();

  const enumRes = useFrattini
    ? enumerateMSGSFrattini(G, aut, { maxRank: options.maxRank })
    : enumerateMSGSDirect(G, aut.pairAuts, { maxRank: options.maxRank });
  const tEnum = Date.now();

  // Verify MSGS & find Hamiltonian cycles for every orbit rep
  const rankDist = {};
  const degDist = {};
  let minDeg = Infinity;
  let maxDeg = 0;
  let maxRankFound = 0;
  let failedOrbits = 0;
  const orbitsOut = [];

  for (let i = 0; i < enumRes.reps.length; i++) {
    const rep = enumRes.reps[i];
    if (options.verifyAllMSGS !== false) {
      if (!verifyMSGSDirectly(G, rep.pairs)) {
        throw new Error(`${G.name}: orbit ${i} (${rep.pairs}) FAILED direct MSGS verification!`);
      }
    }
    rankDist[rep.rank] = (rankDist[rep.rank] || 0) + 1;
    degDist[rep.degree] = (degDist[rep.degree] || 0) + 1;
    if (rep.degree < minDeg) minDeg = rep.degree;
    if (rep.degree > maxDeg) maxDeg = rep.degree;
    if (rep.rank > maxRankFound) maxRankFound = rep.rank;

    const cycle = findHamiltonianCycle(G, rep.pairs, {
      seed: 0x1234567 + i * 2654435761,
      maxRestarts: options.maxRestarts || 500,
    });
    if (!cycle) {
      failedOrbits++;
      console.error(`  [WARN] ${G.name} orbit ${i} pairs=${JSON.stringify(rep.pairs)} deg=${rep.degree}: NO CYCLE FOUND!`);
    } else {
      const chk = verifyHamiltonianCycle(G, rep.pairs, cycle);
      if (!chk.ok) {
        throw new Error(`${G.name} orbit ${i}: cycle failed verification: ${chk.reason}`);
      }
    }

    orbitsOut.push({
      id: i,
      pairs: rep.pairs,
      elements: pairIdsToElements(G, rep.pairs),
      rank: rep.rank,
      degree: rep.degree,
      stabSize: rep.stabSize,
      orbitSize: rep.orbitSize,
      hamiltonianCycle: cycle,
    });
  }

  const tHam = Date.now();

  const cert = {
    schema: 'lovasz-cayley-certificate-v1',
    groupName: G.name,
    verificationMode: mode,
    invariants: inv,
    autGroup: {
      order: aut.order,
      generators: aut.generators.map((g) => Array.from(g)),
    },
    atomicPairs: G.pairs.map((p) => (p.a === p.b ? [p.a] : [p.a, p.b])),
    multiplicationTableFlat: Array.from(G.mul),
    enumeration: {
      method: enumRes.method,
      numOrbits: enumRes.numOrbits,
      totalMSGS: enumRes.totalMSGS,
      frattiniOrder: inv.frattiniOrder,
      quotientOrbits: enumRes.quotientOrbits || null,
      rankDistribution: rankDist,
      degreeDistribution: degDist,
      minDegree: minDeg === Infinity ? 0 : minDeg,
      maxDegree: maxDeg,
      maxRank: maxRankFound,
    },
    hamiltonianVerification: {
      allHamiltonian: failedOrbits === 0,
      verifiedOrbits: orbitsOut.length - failedOrbits,
      failedOrbits,
      timingsMs: {
        invariants: tInv - t0,
        autGroup: tAut - tInv,
        enumeration: tEnum - tAut,
        hamiltonian: tHam - tEnum,
        total: tHam - t0,
      },
    },
    orbits: orbitsOut,
  };

  let certPath = null;
  if (options.saveCert !== false) {
    fs.mkdirSync(certDir, { recursive: true });
    const suffix = options.certSuffix || '';
    certPath = path.join(certDir, `${G.name}${suffix}.json`);
    fs.writeFileSync(certPath, serializeCertificateCompact(cert), 'utf8');
  }

  return { cert, certPath };
}

module.exports = {
  runGroupVerification,
  serializeCertificateCompact,
};
