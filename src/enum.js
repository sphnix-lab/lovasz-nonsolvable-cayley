'use strict';

/**
 * Exact Aut(G)-orbit enumeration of Minimal Symmetric Generating Sets (MSGS).
 * Supports:
 *   1. Direct orderly enumeration (Orbit-Ordered Lex-Min Prefix + Maximal Subgroup Hitting-Set).
 *   2. Exact Frattini-Lifted enumeration for groups with |Phi(G)| > 1.
 * Both compute exact Orbit-Stabilizer sums and cross-check completeness.
 */

function computePairHitMasks(G) {
  const sub = G.computeSubgroupStructure();
  const maxSubs = sub.maximalSubgroups;
  const r = maxSubs.length;
  const m = G.pairs.length;

  if (r <= 64) {
    const hitLo = new Int32Array(m);
    const hitHi = new Int32Array(m);
    for (let pi = 0; pi < m; pi++) {
      const x = G.pairs[pi].a;
      const xw = x >>> 5;
      const xm = 1 << (x & 31);
      let lo = 0;
      let hi = 0;
      for (let j = 0; j < r; j++) {
        // Pair p hits M_j iff x is NOT in M_j
        if ((maxSubs[j].bits[xw] & xm) === 0) {
          if (j < 32) lo |= 1 << j;
          else hi |= 1 << (j - 32);
        }
      }
      hitLo[pi] = lo;
      hitHi[pi] = hi;
    }
    const allLo = r === 0 ? 0 : (r >= 32 ? -1 : ((-1 >>> (32 - r)) | 0));
    const allHi = r <= 32 ? 0 : (r >= 64 ? -1 : ((-1 >>> (64 - r)) | 0));
    return { mode: 'u64', r, hitLo, hitHi, allLo, allHi };
  } else {
    const hitBig = new Array(m);
    for (let pi = 0; pi < m; pi++) {
      const x = G.pairs[pi].a;
      const xw = x >>> 5;
      const xm = 1 << (x & 31);
      let mask = 0n;
      for (let j = 0; j < r; j++) {
        if ((maxSubs[j].bits[xw] & xm) === 0) {
          mask |= 1n << BigInt(j);
        }
      }
      hitBig[pi] = mask;
    }
    const allBig = (1n << BigInt(r)) - 1n;
    return { mode: 'bigint', r, hitBig, allBig };
  }
}

/**
 * Direct exact enumeration of A-orbits of MSGS of G.
 * pairAuts: Array<Uint16Array> representing a group A of permutations on 0..m-1.
 * options: { maxRank?: number, progressEvery?: number }
 */
function enumerateMSGSDirect(G, pairAuts, options = {}) {
  const maxRank = Math.min(options.maxRank || 31, 31);
  const m = G.pairs.length;
  const numAuts = pairAuts.length;
  const masks = computePairHitMasks(G);

  // Filter out Frattini pairs (hit === 0); they can NEVER appear in any MSGS.
  const activeOrig = [];
  for (let pi = 0; pi < m; pi++) {
    const nonZero = masks.mode === 'u64'
      ? (masks.hitLo[pi] !== 0 || masks.hitHi[pi] !== 0)
      : (masks.hitBig[pi] !== 0n);
    if (nonZero) activeOrig.push(pi);
  }

  // Partition activeOrig into A-orbits
  const visited = new Uint8Array(m);
  const orbits = [];
  for (const pi of activeOrig) {
    if (visited[pi]) continue;
    const orb = [];
    for (let ai = 0; ai < numAuts; ai++) {
      const q = pairAuts[ai][pi];
      if (!visited[q]) {
        visited[q] = 1;
        orb.push(q);
      }
    }
    orb.sort((a, b) => a - b);
    orbits.push(orb);
  }

  // Sort orbits by DESCENDING size (so big subtrees have tiny stabilizers!)
  orbits.sort((a, b) => b.length - a.length || a[0] - b[0]);

  // Relabel active pairs 0..M-1 grouped by A-orbit
  const M = activeOrig.length;
  const newToOrig = new Uint16Array(M);
  const origToNew = new Int32Array(m).fill(-1);
  const orbitOf = new Int32Array(M);
  const orbitStart = new Int32Array(orbits.length);

  let idx = 0;
  for (let c = 0; c < orbits.length; c++) {
    orbitStart[c] = idx;
    for (const orig of orbits[c]) {
      newToOrig[idx] = orig;
      origToNew[orig] = idx;
      orbitOf[idx] = c;
      idx++;
    }
  }

  // Remap pairAuts to 0..M-1
  const remappedAuts = new Array(numAuts);
  for (let ai = 0; ai < numAuts; ai++) {
    const oldP = pairAuts[ai];
    const newP = new Uint16Array(M);
    for (let i = 0; i < M; i++) {
      const mapped = origToNew[oldP[newToOrig[i]]];
      if (mapped < 0) throw new Error('Aut mapped non-Frattini pair into Frattini!');
      newP[i] = mapped;
    }
    remappedAuts[ai] = newP;
  }

  // For each x in 0..M-1, precompute list of aut indices ai such that remappedAuts[ai][x] === orbitStart[orbitOf[x]]
  const autsToStart = Array.from({ length: M }, () => []);
  for (let ai = 0; ai < numAuts; ai++) {
    const p = remappedAuts[ai];
    for (let x = 0; x < M; x++) {
      if (p[x] === orbitStart[orbitOf[x]]) {
        autsToStart[x].push(ai);
      }
    }
  }

  // Fast canonicality & stabilizer check for T = prefix[0..len-1]
  // Assumes prefix[0] === orbitStart[orbitOf[prefix[0]]] and prefix is strictly increasing.
  const imgBuf = new Uint16Array(32);
  function checkCanonicalAndStab(prefix, len) {
    const p0 = prefix[0];
    const c0 = orbitOf[p0];
    let stab = 0;
    for (let xi = 0; xi < len; xi++) {
      const x = prefix[xi];
      if (orbitOf[x] !== c0) break; // Since prefix is sorted and orbits are contiguous!
      const list = autsToStart[x];
      for (let li = 0; li < list.length; li++) {
        const perm = remappedAuts[list[li]];
        // Map prefix through perm and insertion-sort into imgBuf
        for (let k = 0; k < len; k++) {
          const val = perm[prefix[k]];
          let j = k;
          while (j > 0 && imgBuf[j - 1] > val) {
            imgBuf[j] = imgBuf[j - 1];
            j--;
          }
          imgBuf[j] = val;
        }
        // Compare imgBuf[0..len-1] with prefix[0..len-1]
        let cmp = 0;
        for (let k = 0; k < len; k++) {
          if (imgBuf[k] !== prefix[k]) {
            cmp = imgBuf[k] < prefix[k] ? -1 : 1;
            break;
          }
        }
        if (cmp < 0) return 0; // Not canonical!
        if (cmp === 0) stab++;
      }
    }
    return stab; // >= 1 since identity maps p0 -> p0
  }

  const reps = [];
  let totalMSGS = 0n;
  let nodesVisited = 0;
  const prefix = new Uint16Array(32);

  if (masks.mode === 'u64') {
    const hitLo = new Int32Array(M);
    const hitHi = new Int32Array(M);
    for (let i = 0; i < M; i++) {
      hitLo[i] = masks.hitLo[newToOrig[i]];
      hitHi[i] = masks.hitHi[newToOrig[i]];
    }
    const suffixOrLo = new Int32Array(M + 1);
    const suffixOrHi = new Int32Array(M + 1);
    for (let i = M - 1; i >= 0; i--) {
      suffixOrLo[i] = suffixOrLo[i + 1] | hitLo[i];
      suffixOrHi[i] = suffixOrHi[i + 1] | hitHi[i];
    }
    const allLo = masks.allLo;
    const allHi = masks.allHi;

    const uniqLo = Array.from({ length: 32 }, () => new Int32Array(32));
    const uniqHi = Array.from({ length: 32 }, () => new Int32Array(32));

    function dfs(depth, startIdx, covLo, covHi) {
      nodesVisited++;
      const curULo = uniqLo[depth];
      const curUHi = uniqHi[depth];
      const nxtULo = uniqLo[depth + 1];
      const nxtUHi = uniqHi[depth + 1];

      for (let p = startIdx; p < M; p++) {
        // Suffix reachability check: if remaining elements can't complete cover, break!
        if (((covLo | suffixOrLo[p]) !== allLo) || ((covHi | suffixOrHi[p]) !== allHi)) {
          break;
        }
        const hLo = hitLo[p];
        const hHi = hitHi[p];
        const newOnlyLo = hLo & ~covLo;
        const newOnlyHi = hHi & ~covHi;
        if (newOnlyLo === 0 && newOnlyHi === 0) continue; // p adds nothing new

        // Check irredundancy for all earlier elements
        let ok = true;
        for (let i = 0; i < depth; i++) {
          const uLo = curULo[i] & ~hLo;
          const uHi = curUHi[i] & ~hHi;
          if (uLo === 0 && uHi === 0) {
            ok = false;
            break;
          }
          nxtULo[i] = uLo;
          nxtUHi[i] = uHi;
        }
        if (!ok) continue;

        prefix[depth] = p;
        const stab = checkCanonicalAndStab(prefix, depth + 1);
        if (stab === 0) continue;

        const newCovLo = covLo | hLo;
        const newCovHi = covHi | hHi;

        if (newCovLo === allLo && newCovHi === allHi) {
          // Found an exact canonical MSGS!
          const origPairs = [];
          let degree = 0;
          for (let i = 0; i <= depth; i++) {
            const op = newToOrig[prefix[i]];
            origPairs.push(op);
            degree += G.pairs[op].size;
          }
          origPairs.sort((a, b) => a - b);
          if (numAuts % stab !== 0) {
            throw new Error(`Orbit-Stabilizer divisibility error: ${numAuts} % ${stab} !== 0`);
          }
          const orbitSize = numAuts / stab;
          totalMSGS += BigInt(orbitSize);
          reps.push({
            pairs: origPairs,
            rank: depth + 1,
            degree,
            stabSize: stab,
            orbitSize,
          });
        } else if (depth + 1 < maxRank) {
          nxtULo[depth] = newOnlyLo;
          nxtUHi[depth] = newOnlyHi;
          dfs(depth + 1, p + 1, newCovLo, newCovHi);
        }
      }
    }

    // Level 0: only iterate over orbitStart[c] (lex-min of each orbit!)
    for (let c = 0; c < orbits.length; c++) {
      const p0 = orbitStart[c];
      if ((suffixOrLo[p0] !== allLo) || (suffixOrHi[p0] !== allHi)) break;
      const hLo = hitLo[p0];
      const hHi = hitHi[p0];
      prefix[0] = p0;
      if (hLo === allLo && hHi === allHi) {
        // Single-pair generating set (cyclic group)
        const stab = checkCanonicalAndStab(prefix, 1);
        const op = newToOrig[p0];
        const orbitSize = numAuts / stab;
        totalMSGS += BigInt(orbitSize);
        reps.push({
          pairs: [op],
          rank: 1,
          degree: G.pairs[op].size,
          stabSize: stab,
          orbitSize,
        });
      } else if (maxRank >= 2) {
        uniqLo[1][0] = hLo;
        uniqHi[1][0] = hHi;
        dfs(1, p0 + 1, hLo, hHi);
      }
    }
  } else {
    // BigInt mode for r > 64 maximal subgroups
    const hitBig = new Array(M);
    for (let i = 0; i < M; i++) hitBig[i] = masks.hitBig[newToOrig[i]];
    const suffixOr = new Array(M + 1).fill(0n);
    for (let i = M - 1; i >= 0; i--) suffixOr[i] = suffixOr[i + 1] | hitBig[i];
    const allBig = masks.allBig;
    const uniqBig = Array.from({ length: 32 }, () => new Array(32).fill(0n));

    function dfsBig(depth, startIdx, cov) {
      nodesVisited++;
      const curU = uniqBig[depth];
      const nxtU = uniqBig[depth + 1];
      for (let p = startIdx; p < M; p++) {
        if ((cov | suffixOr[p]) !== allBig) break;
        const h = hitBig[p];
        const newOnly = h & ~cov;
        if (newOnly === 0n) continue;
        let ok = true;
        for (let i = 0; i < depth; i++) {
          const u = curU[i] & ~h;
          if (u === 0n) { ok = false; break; }
          nxtU[i] = u;
        }
        if (!ok) continue;
        prefix[depth] = p;
        const stab = checkCanonicalAndStab(prefix, depth + 1);
        if (stab === 0) continue;
        const newCov = cov | h;
        if (newCov === allBig) {
          const origPairs = [];
          let degree = 0;
          for (let i = 0; i <= depth; i++) {
            const op = newToOrig[prefix[i]];
            origPairs.push(op);
            degree += G.pairs[op].size;
          }
          origPairs.sort((a, b) => a - b);
          if (numAuts % stab !== 0) throw new Error(`Invalid stab ${stab} dividing ${numAuts}`);
          const orbitSize = numAuts / stab;
          totalMSGS += BigInt(orbitSize);
          reps.push({ pairs: origPairs, rank: depth + 1, degree, stabSize: stab, orbitSize });
        } else if (depth + 1 < maxRank) {
          nxtU[depth] = newOnly;
          dfsBig(depth + 1, p + 1, newCov);
        }
      }
    }

    for (let c = 0; c < orbits.length; c++) {
      const p0 = orbitStart[c];
      if (suffixOr[p0] !== allBig) break;
      const h = hitBig[p0];
      prefix[0] = p0;
      if (h === allBig) {
        const stab = checkCanonicalAndStab(prefix, 1);
        const op = newToOrig[p0];
        if (numAuts % stab !== 0) throw new Error(`Invalid stab ${stab} dividing ${numAuts}`);
        const orbitSize = numAuts / stab;
        totalMSGS += BigInt(orbitSize);
        reps.push({ pairs: [op], rank: 1, degree: G.pairs[op].size, stabSize: stab, orbitSize });
      } else if (maxRank >= 2) {
        uniqBig[1][0] = h;
        dfsBig(1, p0 + 1, h);
      }
    }
  }

  return {
    method: 'direct',
    reps,
    numOrbits: reps.length,
    totalMSGS: totalMSGS.toString(),
    nodesVisited,
    numMaximalSubgroups: masks.r,
    numActivePairs: M,
    numPairOrbits: orbits.length,
  };
}

/**
 * Exact Frattini-Lifted enumeration of Aut(G)-orbits of MSGS of G.
 * Uses the Frattini Minimal-Symmetric-Generating-Set Lifting Bijection Theorem.
 * Cross-checks exact total MSGS count via both quotient fibers and lifted Orbit-Stabilizer sum.
 */
function enumerateMSGSFrattini(G, autGroup, options = {}) {
  const sub = G.computeSubgroupStructure();
  if (sub.frattini.length === 1) {
    return enumerateMSGSDirect(G, autGroup.pairAuts, options);
  }

  const { quotient: Q, proj } = G.quotientBy(sub.frattini);
  const qm = Q.pairs.length;
  const gm = G.pairs.length;

  // Build fiber map: for each pair P in Q, list all pairs p in G projecting onto P
  const fibers = Array.from({ length: qm }, () => []);
  const pairProj = new Int32Array(gm).fill(-1);
  for (let pi = 0; pi < gm; pi++) {
    const a = G.pairs[pi].a;
    const qa = proj[a];
    if (qa === 0) continue; // pair inside Phi(G)
    const qPair = Q.elemToPair[qa];
    pairProj[pi] = qPair;
    fibers[qPair].push(pi);
  }

  // Build induced action rho: Aut(G) -> Sym(P(Q))
  const numAuts = autGroup.order;
  const inducedAll = new Array(numAuts);
  const uniqueMap = new Map();
  const uniqueB = [];

  for (let ai = 0; ai < numAuts; ai++) {
    const gAut = autGroup.auts[ai];
    const qPerm = new Uint16Array(qm);
    for (let qp = 0; qp < qm; qp++) {
      // Pick any lift pair in fibers[qp], apply gAut, project back
      const liftElem = G.pairs[fibers[qp][0]].a;
      const mappedElem = gAut[liftElem];
      const qMapped = proj[mappedElem];
      if (qMapped === 0) throw new Error('Aut(G) failed to preserve Phi(G)!');
      qPerm[qp] = Q.elemToPair[qMapped];
    }
    inducedAll[ai] = qPerm;
    let key = '';
    for (let qp = 0; qp < qm; qp++) key += String.fromCharCode(qPerm[qp] + 33);
    if (!uniqueMap.has(key)) {
      uniqueMap.set(key, uniqueB.length);
      uniqueB.push(qPerm);
    }
  }

  if (numAuts % uniqueB.length !== 0) {
    throw new Error(`Kernel divisibility error: |Aut(G)|=${numAuts}, |Im(rho)|=${uniqueB.length}`);
  }
  const kernelSize = numAuts / uniqueB.length;

  // Step 1: Enumerate all Im(rho)-orbits of MSGS of Q = G / Phi(G)
  const qEnum = enumerateMSGSDirect(Q, uniqueB, options);

  // Step 2: Lift each quotient orbit rep Sbar = [P_1, ..., P_k]
  const liftedReps = [];
  let expectedTotalFromQ = 0n;
  let actualTotalFromG = 0n;
  const gPairAuts = autGroup.pairAuts;

  const setKey = (arr) => arr.join(',');

  for (const qRep of qEnum.reps) {
    const qPairs = qRep.pairs; // sorted array of pair IDs in Q
    const k = qPairs.length;

    // Product of fiber sizes
    let fiberProd = 1n;
    const fLists = [];
    for (let i = 0; i < k; i++) {
      const f = fibers[qPairs[i]];
      fLists.push(f);
      fiberProd *= BigInt(f.length);
    }
    expectedTotalFromQ += BigInt(qRep.orbitSize) * fiberProd;

    // Find exact stabilizer H = { ai in Aut(G) : rho(ai)(qPairs) === qPairs }
    const inQRep = new Uint8Array(qm);
    for (let i = 0; i < k; i++) inQRep[qPairs[i]] = 1;
    const H = [];
    for (let ai = 0; ai < numAuts; ai++) {
      const qp = inducedAll[ai];
      let ok = true;
      for (let i = 0; i < k; i++) {
        if (!inQRep[qp[qPairs[i]]]) {
          ok = false;
          break;
        }
      }
      if (ok) H.push(ai);
    }
    if (H.length !== qRep.stabSize * kernelSize) {
      throw new Error(`Stabilizer size mismatch on lift: ${H.length} vs ${qRep.stabSize * kernelSize}`);
    }

    // Enumerate Cartesian product fLists[0] x ... x fLists[k-1]
    const allLifts = [];
    const cur = new Array(k);
    function genProd(d) {
      if (d === k) {
        const s = cur.slice().sort((a, b) => a - b);
        allLifts.push(s);
        return;
      }
      const fl = fLists[d];
      for (let i = 0; i < fl.length; i++) {
        cur[d] = fl[i];
        genProd(d + 1);
      }
    }
    genProd(0);

    // Partition allLifts into H-orbits
    const seen = new Set();
    for (const s of allLifts) {
      const sk = setKey(s);
      if (seen.has(sk)) continue;
      // Compute full H-orbit of s
      const orbitMap = new Map();
      let bestArr = s;
      let bestKey = sk;
      for (let hi = 0; hi < H.length; hi++) {
        const perm = gPairAuts[H[hi]];
        const img = new Array(k);
        for (let i = 0; i < k; i++) img[i] = perm[s[i]];
        img.sort((a, b) => a - b);
        const ik = setKey(img);
        if (!orbitMap.has(ik)) {
          orbitMap.set(ik, img);
          seen.add(ik);
          // Compare lexicographically to pick canonical rep
          let smaller = false;
          for (let i = 0; i < k; i++) {
            if (img[i] !== bestArr[i]) {
              smaller = img[i] < bestArr[i];
              break;
            }
          }
          if (smaller) {
            bestArr = img;
            bestKey = ik;
          }
        }
      }
      const hOrbitSize = orbitMap.size;
      if (H.length % hOrbitSize !== 0) {
        throw new Error(`H-orbit divisibility error: ${H.length} % ${hOrbitSize} !== 0`);
      }
      const stabSize = H.length / hOrbitSize;
      if (numAuts % stabSize !== 0) {
        throw new Error(`Aut(G)-orbit divisibility error: ${numAuts} % ${stabSize} !== 0`);
      }
      const orbitSize = numAuts / stabSize;
      actualTotalFromG += BigInt(orbitSize);

      let degree = 0;
      for (let i = 0; i < k; i++) degree += G.pairs[bestArr[i]].size;
      liftedReps.push({
        pairs: bestArr,
        rank: k,
        degree,
        stabSize,
        orbitSize,
      });
    }
  }

  if (expectedTotalFromQ !== actualTotalFromG) {
    throw new Error(
      `Frattini lifting Orbit-Stabilizer mismatch! Expected ${expectedTotalFromQ}, got ${actualTotalFromG}`
    );
  }

  return {
    method: 'frattini-lifted',
    frattiniOrder: sub.frattini.length,
    quotientOrder: Q.n,
    quotientOrbits: qEnum.numOrbits,
    quotientTotalMSGS: qEnum.totalMSGS,
    inducedAutOrder: uniqueB.length,
    kernelOrder: kernelSize,
    reps: liftedReps,
    numOrbits: liftedReps.length,
    totalMSGS: actualTotalFromG.toString(),
    expectedTotalFromQuotient: expectedTotalFromQ.toString(),
    numMaximalSubgroups: sub.maximalSubgroups.length,
  };
}

/**
 * Independent verification that a pair-set S is a genuine MSGS of G
 * (directly using subgroup closure, NO maximal-subgroup cache!).
 */
function verifyMSGSDirectly(G, pairIds) {
  const elems = [];
  for (const pi of pairIds) {
    const p = G.pairs[pi];
    elems.push(p.a);
    if (p.b !== p.a) elems.push(p.b);
  }
  if (G.closureBitsetFromGens(elems).size !== G.n) return false;
  for (let omit = 0; omit < pairIds.length; omit++) {
    const subElems = [];
    for (let i = 0; i < pairIds.length; i++) {
      if (i === omit) continue;
      const p = G.pairs[pairIds[i]];
      subElems.push(p.a);
      if (p.b !== p.a) subElems.push(p.b);
    }
    if (G.closureBitsetFromGens(subElems).size === G.n) return false;
  }
  return true;
}

module.exports = {
  enumerateMSGSDirect,
  enumerateMSGSFrattini,
  verifyMSGSDirectly,
  computePairHitMasks,
};
