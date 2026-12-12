'use strict';

/**
 * Exact computation of Aut(G) for finite groups of order <= ~1000.
 */

function computeElementSignatures(G) {
  const n = G.n;
  const mul = G.mul;
  const sub = G.computeSubgroupStructure();

  const inCenter = new Uint8Array(n);
  for (const x of G.center) inCenter[x] = 1;
  const inDerived = new Uint8Array(n);
  for (const x of G.derived) inDerived[x] = 1;
  const inFrattini = new Uint8Array(n);
  for (const x of sub.frattini) inFrattini[x] = 1;

  const numRoots2 = new Uint16Array(n);
  const numRoots3 = new Uint16Array(n);
  for (let y = 0; y < n; y++) {
    const y2 = mul[y * n + y];
    numRoots2[y2]++;
    const y3 = mul[y2 * n + y];
    numRoots3[y3]++;
  }

  const sigs = new Array(n);
  const classes = new Map();
  for (let x = 0; x < n; x++) {
    const x2 = mul[x * n + x];
    const x3 = mul[x2 * n + x];
    const sig = [
      G.elemOrder[x],
      G.conjClassSize[x],
      inCenter[x],
      inDerived[x],
      inFrattini[x],
      numRoots2[x],
      numRoots3[x],
      G.conjClassSize[x2],
      G.conjClassSize[x3],
    ].join(':');
    sigs[x] = sig;
    if (!classes.has(sig)) classes.set(sig, []);
    classes.get(sig).push(x);
  }
  return { sigs, classes };
}

function findBestGeneratingSet(G, sigs, classes) {
  const n = G.n;
  // Collect one representative per signature class (excluding 0), sorted by class size ascending
  const reps = [];
  for (const [sig, arr] of classes.entries()) {
    if (arr[0] === 0) continue;
    reps.push({ rep: arr[0], size: arr.length, sig, arr });
  }
  reps.sort((a, b) => a.size - b.size);

  // Try to find a 2-element generating set minimizing classSize(g1) * classSize(g2)
  let best2 = null;
  let best2Cost = Infinity;
  // To keep this instant, test pairs where g1 is a rep from each signature class and g2 is any element
  for (let i = 0; i < reps.length; i++) {
    const g1 = reps[i].rep;
    const c1 = reps[i].size;
    if (c1 * reps[0].size >= best2Cost) break;
    // Check if g1 alone generates G (cyclic)
    if (G.elemOrder[g1] === n) {
      return [g1];
    }
    for (let g2 = 1; g2 < n; g2++) {
      const c2 = classes.get(sigs[g2]).length;
      const cost = c1 * c2;
      if (cost >= best2Cost) continue;
      if (G.closureBitsetFromGens([g1, g2]).size === n) {
        best2Cost = cost;
        best2 = [g1, g2];
      }
    }
  }
  if (best2 && best2Cost <= 50000) {
    return best2;
  }

  // Otherwise greedy generating set choosing smallest signature classes
  const gens = [];
  let cur = G.closureBitsetFromGens([]);
  while (cur.size < n) {
    let bestG = -1;
    let bestScore = Infinity;
    for (let x = 1; x < n; x++) {
      if ((cur.bits[x >>> 5] & (1 << (x & 31))) !== 0) continue;
      const sz = classes.get(sigs[x]).length;
      if (sz < bestScore) {
        bestScore = sz;
        bestG = x;
      }
    }
    gens.push(bestG);
    cur = G.closureBitsetFromGens(gens);
  }
  if (best2 && gens.length > 2) {
    let greedyCost = 1;
    for (const g of gens) greedyCost *= classes.get(sigs[g]).length;
    if (best2Cost < greedyCost) return best2;
  }
  return gens;
}

function verifyAutomorphismFull(G, phi) {
  const n = G.n;
  const mul = G.mul;
  if (phi.length !== n || phi[0] !== 0) return false;
  const seen = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    const v = phi[i];
    if (v >= n || seen[v]) return false;
    seen[v] = 1;
  }
  for (let a = 0; a < n; a++) {
    const aBase = a * n;
    const paBase = phi[a] * n;
    for (let b = 0; b < n; b++) {
      if (phi[mul[aBase + b]] !== mul[paBase + phi[b]]) return false;
    }
  }
  return true;
}

function composePerm(p, q) {
  // (p o q)(x) = p[q[x]]
  const n = p.length;
  const r = new Uint16Array(n);
  for (let i = 0; i < n; i++) r[i] = p[q[i]];
  return r;
}

function permKey(p) {
  // Fast string key
  let s = '';
  for (let i = 0; i < p.length; i++) {
    s += String.fromCharCode(p[i] + 33);
  }
  return s;
}

/**
 * Extract a small generating set for Aut(G) from the full list of automorphisms,
 * and verify that the generators generate the exact full list of automorphisms.
 */
function extractAutGenerators(G, auts) {
  const n = G.n;
  const id = new Uint16Array(n);
  for (let i = 0; i < n; i++) id[i] = i;

  const gens = [];
  const generated = new Map();
  const genList = [id];
  generated.set(permKey(id), id);

  const expand = () => {
    let head = 0;
    while (head < genList.length) {
      const cur = genList[head++];
      for (let i = 0; i < gens.length; i++) {
        const nxt = composePerm(cur, gens[i]);
        const k = permKey(nxt);
        if (!generated.has(k)) {
          generated.set(k, nxt);
          genList.push(nxt);
        }
      }
    }
  };

  for (let i = 0; i < auts.length; i++) {
    const k = permKey(auts[i]);
    if (!generated.has(k)) {
      gens.push(auts[i]);
      expand();
      if (genList.length === auts.length) break;
    }
  }

  if (genList.length !== auts.length) {
    throw new Error(`Aut(G) generator closure mismatch: ${genList.length} vs ${auts.length}`);
  }
  for (const g of gens) {
    if (!verifyAutomorphismFull(G, g)) {
      throw new Error(`Aut(G) generator failed full homomorphism check!`);
    }
  }
  return gens;
}

/**
 * Compute full Aut(G) exactly.
 * Returns {
 *   order: number,
 *   auts: Array<Uint16Array>,         // permutations on 0..n-1
 *   generators: Array<Uint16Array>,   // small generating set of Aut(G)
 *   pairAuts: Array<Uint16Array>,     // induced permutations on atomic pairs 0..m-1
 *   searchGens: Array<number>,
 * }
 */
function computeAutGroup(G) {
  if (G._autGroup) return G._autGroup;
  const n = G.n;
  const mul = G.mul;
  const inv = G.inv;
  const { sigs, classes } = computeElementSignatures(G);
  const gens = findBestGeneratingSet(G, sigs, classes);
  const d = gens.length;

  // Build prefix subgroup BFS trees for k = 0..d-1
  const levels = [];
  let prevElems = [0];
  const inPrev = new Uint8Array(n);
  inPrev[0] = 1;

  for (let k = 0; k < d; k++) {
    const curGens = gens.slice(0, k + 1);
    const elems = prevElems.slice();
    const inCur = new Uint8Array(inPrev);
    const parent = new Int32Array(n).fill(-1);
    const genUsed = new Int8Array(n).fill(-1);
    const newlyAdded = [];

    let head = 0;
    while (head < elems.length) {
      const x = elems[head++];
      const xBase = x * n;
      for (let j = 0; j <= k; j++) {
        const y = mul[xBase + curGens[j]];
        if (!inCur[y]) {
          inCur[y] = 1;
          parent[y] = x;
          genUsed[y] = j;
          elems.push(y);
          newlyAdded.push(y);
        }
      }
    }

    // Precompute pairwise order invariants with earlier gens
    const relOrders = [];
    for (let j = 0; j < k; j++) {
      relOrders.push({
        j,
        ordProd: G.elemOrder[mul[gens[j] * n + gens[k]]],
        ordProdRev: G.elemOrder[mul[gens[k] * n + gens[j]]],
        ordDiff: G.elemOrder[mul[gens[j] * n + inv[gens[k]]]],
      });
    }

    levels.push({
      k,
      gen: gens[k],
      candidates: classes.get(sigs[gens[k]]),
      elems,
      newlyAdded,
      parent,
      genUsed,
      relOrders,
    });
    prevElems = elems;
    inPrev.set(inCur);
  }

  if (prevElems.length !== n) {
    throw new Error(`Selected generators do not generate ${G.name}`);
  }

  const auts = [];
  const phi = new Int32Array(n).fill(-1);
  phi[0] = 0;
  const usedImg = new Uint8Array(n);
  usedImg[0] = 1;
  const chosenH = new Int32Array(d);

  function backtrack(k) {
    const lv = levels[k];
    const cands = lv.candidates;
    const newlyAdded = lv.newlyAdded;
    const parent = lv.parent;
    const genUsed = lv.genUsed;
    const elems = lv.elems;
    const relOrders = lv.relOrders;

    for (let ci = 0; ci < cands.length; ci++) {
      const hk = cands[ci];
      // Check quick pairwise order invariants
      let ok = true;
      for (let ri = 0; ri < relOrders.length; ri++) {
        const ro = relOrders[ri];
        const hj = chosenH[ro.j];
        if (
          G.elemOrder[mul[hj * n + hk]] !== ro.ordProd ||
          G.elemOrder[mul[hk * n + hj]] !== ro.ordProdRev ||
          G.elemOrder[mul[hj * n + inv[hk]]] !== ro.ordDiff
        ) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;

      chosenH[k] = hk;

      // Extend phi on newlyAdded elements via BFS tree, checking injectivity
      let assignedCount = 0;
      for (let i = 0; i < newlyAdded.length; i++) {
        const y = newlyAdded[i];
        const img = mul[phi[parent[y]] * n + chosenH[genUsed[y]]];
        if (usedImg[img]) {
          ok = false;
          break;
        }
        phi[y] = img;
        usedImg[img] = 1;
        assignedCount++;
      }

      // Check homomorphism edges for all x in elems and all j <= k
      if (ok) {
        outer: for (let i = 0; i < elems.length; i++) {
          const x = elems[i];
          const xBase = x * n;
          const pxBase = phi[x] * n;
          for (let j = 0; j <= k; j++) {
            if (phi[mul[xBase + gens[j]]] !== mul[pxBase + chosenH[j]]) {
              ok = false;
              break outer;
            }
          }
        }
      }

      if (ok) {
        if (k + 1 === d) {
          const perm = new Uint16Array(n);
          for (let x = 0; x < n; x++) perm[x] = phi[x];
          auts.push(perm);
        } else {
          backtrack(k + 1);
        }
      }

      // Undo assignments
      for (let i = 0; i < assignedCount; i++) {
        const y = newlyAdded[i];
        usedImg[phi[y]] = 0;
        phi[y] = -1;
      }
    }
  }

  backtrack(0);

  // Extract small generating set and verify every generator fully + exact group closure!
  const generators = extractAutGenerators(G, auts);

  // Build induced permutations on atomic symmetric pairs
  const m = G.pairs.length;
  const pairAuts = new Array(auts.length);
  for (let ai = 0; ai < auts.length; ai++) {
    const p = auts[ai];
    const pp = new Uint16Array(m);
    for (let pi = 0; pi < m; pi++) {
      pp[pi] = G.elemToPair[p[G.pairs[pi].a]];
    }
    pairAuts[ai] = pp;
  }

  G._autGroup = {
    order: auts.length,
    auts,
    generators,
    pairAuts,
    searchGens: gens,
  };
  return G._autGroup;
}

module.exports = {
  computeAutGroup,
  verifyAutomorphismFull,
  composePerm,
  permKey,
};
