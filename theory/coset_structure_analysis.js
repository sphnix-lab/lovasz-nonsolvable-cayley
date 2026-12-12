'use strict';

/**
 * Coset Structure Analysis on PSL(2,5) = A5, PSL(2,7), and PSL(2,9) = A6.
 *
 * Loads verified exhaustive certificates from certificates/{A5,PSL27,A6}.json and analyzes
 * EVERY Aut(G)-orbit of minimal symmetric generating sets (20 + 48 + 156 = 224 orbits):
 *   1. Identifies exact Borel subgroups B_q (index q+1), all maximal subgroups, and dihedral subgroups.
 *   2. Checks whether S generates a Borel subgroup B_q (S \cap B_q generates B_q), or any maximal/large subgroup.
 *   3. Maps the existing certified Hamiltonian cycle into left cosets G/B_q and computes transition/revisit statistics.
 *   4. Tests whether Cay(G, S) admits a 1-pass Borel Coset-Lifted Hamiltonian Cycle (deterministic construction
 *      when <S \cap B> = B, plus mathematical proof of impossibility when <S \cap B> != B).
 *   5. Tests 1-pass coset-lifting over ANY proper subgroup H = <S_0> (S_0 strict subset of S), including
 *      maximal subgroups and cyclic subgroups <s> for rank-2 generating sets.
 */

const fs = require('fs');
const path = require('path');

const ROOT = path.resolve(__dirname, '..');

function loadCert(filename) {
  const full = path.join(ROOT, 'certificates', filename);
  return JSON.parse(fs.readFileSync(full, 'utf8'));
}

class GroupFromCert {
  constructor(cert) {
    this.cert = cert;
    this.name = cert.groupName;
    this.n = cert.invariants.order;
    this.mul = Uint16Array.from(cert.multiplicationTableFlat);
    this.inv = new Uint16Array(this.n);
    this.elemOrder = new Uint16Array(this.n);
    for (let a = 0; a < this.n; a++) {
      const base = a * this.n;
      for (let b = 0; b < this.n; b++) {
        if (this.mul[base + b] === 0) {
          this.inv[a] = b;
          break;
        }
      }
      let cur = a, ord = 1;
      while (cur !== 0) {
        cur = this.mul[cur * this.n + a];
        ord++;
      }
      this.elemOrder[a] = ord;
    }
    this.pairs = cert.atomicPairs;
    this.autGens = cert.autGroup.generators;
    this.autOrder = cert.autGroup.order;
  }

  m(a, b) {
    return this.mul[a * this.n + b];
  }

  generateSubgroup(gens) {
    const n = this.n;
    const inH = new Uint8Array(n);
    inH[0] = 1;
    const list = [0];
    let head = 0;
    while (head < list.length) {
      const x = list[head++];
      const xBase = x * n;
      for (let i = 0; i < gens.length; i++) {
        const y = this.mul[xBase + gens[i]];
        if (!inH[y]) {
          inH[y] = 1;
          list.push(y);
        }
      }
    }
    list.sort((a, b) => a - b);
    return { elements: list, mask: inH, size: list.length };
  }

  conjugateSubgroup(H, g) {
    const n = this.n;
    const gi = this.inv[g];
    const elems = H.elements.map(x => this.m(this.m(g, x), gi));
    elems.sort((a, b) => a - b);
    const mask = new Uint8Array(n);
    for (const e of elems) mask[e] = 1;
    return { elements: elems, mask, size: elems.length, key: elems.join(',') };
  }

  conjugacyClassOfSubgroup(H) {
    const seen = new Map();
    for (let g = 0; g < this.n; g++) {
      const c = this.conjugateSubgroup(H, g);
      if (!seen.has(c.key)) seen.set(c.key, c);
    }
    return Array.from(seen.values());
  }

  // Left cosets of H: returns { cosets: Array<Array<number>>, cosetOf: Int32Array }
  leftCosets(H) {
    const n = this.n;
    const cosetOf = new Int32Array(n).fill(-1);
    const cosets = [];
    for (let g = 0; g < n; g++) {
      if (cosetOf[g] !== -1) continue;
      const cid = cosets.length;
      const c = [];
      for (const h of H.elements) {
        const x = this.m(g, h);
        cosetOf[x] = cid;
        c.push(x);
      }
      cosets.push(c);
    }
    return { cosets, cosetOf };
  }

  // Check if left-multiplication action on G/H is 2-transitive
  is2Transitive(H) {
    const { cosets, cosetOf } = this.leftCosets(H);
    const m = cosets.length;
    if (m < 3) return false;
    // H stabilizes coset 0. Action is 2-transitive iff H acts transitively on cosets 1..m-1.
    const reached = new Uint8Array(m);
    const rep1 = cosets[1][0];
    for (const h of H.elements) {
      reached[cosetOf[this.m(h, rep1)]] = 1;
    }
    for (let i = 1; i < m; i++) {
      if (!reached[i]) return false;
    }
    return true;
  }

  // Find ALL subgroups of G (exact BFS over cyclic + 2-gen + 3-gen closure)
  findAllSubgroups() {
    const n = this.n;
    const byKey = new Map();
    const add = (H) => {
      const key = H.elements.join(',');
      if (!byKey.has(key)) {
        H.key = key;
        byKey.set(key, H);
        return true;
      }
      return false;
    };
    add(this.generateSubgroup([]));
    // All cyclic subgroups
    const cyclics = [];
    for (let x = 1; x < n; x++) {
      const H = this.generateSubgroup([x]);
      if (add(H)) cyclics.push(H);
    }
    // Expand by adding elements not in H
    const queue = Array.from(byKey.values());
    let head = 0;
    while (head < queue.length) {
      const H = queue[head++];
      if (H.size === n) continue;
      // Add representatives of cyclic subgroups not contained in H
      for (let i = 0; i < cyclics.length; i++) {
        const C = cyclics[i];
        // Pick generator C.elements[1] if not in H
        const gen = C.elements[1];
        if (H.mask[gen]) continue;
        const K = this.generateSubgroup([...H.elements, gen]);
        if (add(K)) queue.push(K);
      }
    }
    return Array.from(byKey.values());
  }

  // Classify isomorphism structure loosely via order, order distribution, derived subgroup order, center order
  describeSubgroup(H) {
    const n = this.n;
    const elems = H.elements;
    const ordDist = {};
    for (const x of elems) {
      const o = this.elemOrder[x];
      ordDist[o] = (ordDist[o] || 0) + 1;
    }
    // Commutators
    const comms = [];
    for (const a of elems) {
      for (const b of elems) {
        const c = this.m(this.m(this.inv[a], this.inv[b]), this.m(a, b));
        comms.push(c);
      }
    }
    const derived = this.generateSubgroup(comms);
    let centerSize = 0;
    for (const a of elems) {
      let ok = true;
      for (const b of elems) {
        if (this.m(a, b) !== this.m(b, a)) { ok = false; break; }
      }
      if (ok) centerSize++;
    }
    // Check if dihedral D_{2k}: order 2k, has element of order k, and k involutions outside <r>
    let label = `ord=${H.size},|H'|=${derived.size},|Z|=${centerSize}`;
    if (H.size === 10 && ordDist[2] === 5 && ordDist[5] === 4) label = 'D10 (Borel B5)';
    else if (H.size === 12 && ordDist[2] === 3 && ordDist[3] === 8) label = 'A4';
    else if (H.size === 6 && ordDist[2] === 3 && ordDist[3] === 2) label = 'S3 (D6)';
    else if (H.size === 21 && ordDist[3] === 14 && ordDist[7] === 6) label = 'C7:C3 (Borel B7)';
    else if (H.size === 24 && ordDist[2] === 9 && ordDist[3] === 8 && ordDist[4] === 6) label = 'S4';
    else if (H.size === 36 && ordDist[2] === 9 && ordDist[3] === 8 && ordDist[4] === 18) label = 'C3^2:C4 (Borel B9)';
    else if (H.size === 60 && derived.size === 60) label = 'A5';
    else if (H.size === 8 && ordDist[2] === 5 && ordDist[4] === 2) label = 'D8';
    else if (H.size === 16 && ordDist[2] === 9 && ordDist[4] === 2 && ordDist[8] === 4) label = 'D16';
    else if (H.size === 12 && ordDist[2] === 7 && ordDist[3] === 2 && ordDist[6] === 2) label = 'D12';
    return { size: H.size, index: n / H.size, derivedSize: derived.size, centerSize, ordDist, label };
  }
}

/**
 * Find Hamiltonian path from start u to end v inside induced subgraph Cay(H, S_H),
 * where H is a subgroup (elements array) and S_H is symmetric subset of H \ {0}.
 * Uses exact DFS/Warnsdorff for small |H| and Posa fixed-endpoint search for larger |H|.
 */
function findHamiltonianPathInSubgroup(G, H, S_H, u, v, maxRestarts = 80) {
  const h = H.elements.length;
  if (u === v) return null;
  const idxOf = new Map();
  for (let i = 0; i < h; i++) idxOf.set(H.elements[i], i);
  const su = idxOf.get(u);
  const sv = idxOf.get(v);
  if (su === undefined || sv === undefined) return null;

  const deg = S_H.length;
  const adj = new Int32Array(h * deg);
  for (let i = 0; i < h; i++) {
    const x = H.elements[i];
    for (let j = 0; j < deg; j++) {
      adj[i * deg + j] = idxOf.get(G.m(x, S_H[j]));
    }
  }

  // Helper to verify path
  function verifyPath(p) {
    if (!p || p.length !== h || p[0] !== su || p[h - 1] !== sv) return false;
    const seen = new Uint8Array(h);
    for (let i = 0; i < h; i++) {
      if (seen[p[i]]) return false;
      seen[p[i]] = 1;
      if (i + 1 < h) {
        const a = p[i], b = p[i + 1];
        let ok = false;
        for (let j = 0; j < deg; j++) if (adj[a * deg + j] === b) { ok = true; break; }
        if (!ok) return false;
      }
    }
    return true;
  }

  // Exact backtracking with degree-1 pruning for small h <= 24
  if (h <= 24) {
    const path = new Int32Array(h);
    const vis = new Uint8Array(h);
    let nodes = 0;
    const MAX_NODES = 150000;
    path[0] = su;
    vis[su] = 1;

    function dfs(depth, cur) {
      if (++nodes > MAX_NODES) return false;
      if (depth === h - 1) {
        // Check if sv is adjacent to cur
        for (let j = 0; j < deg; j++) {
          if (adj[cur * deg + j] === sv) {
            path[depth] = sv;
            return true;
          }
        }
        return false;
      }
      // Order unvisited neighbors (excluding sv) by Warnsdorff (fewest unvisited neighbors)
      const cands = [];
      for (let j = 0; j < deg; j++) {
        const nb = adj[cur * deg + j];
        if (vis[nb] || nb === sv) continue;
        let cnt = 0;
        for (let k = 0; k < deg; k++) {
          const nn = adj[nb * deg + k];
          if (!vis[nn] && nn !== sv) cnt++;
        }
        cands.push([cnt, nb]);
      }
      cands.sort((a, b) => a[0] - b[0]);
      for (let i = 0; i < cands.length; i++) {
        const nb = cands[i][1];
        vis[nb] = 1;
        path[depth] = nb;
        if (dfs(depth + 1, nb)) return true;
        vis[nb] = 0;
      }
      return false;
    }

    if (dfs(1, su)) {
      const res = Array.from(path).map(i => H.elements[i]);
      return res;
    }
    if (nodes <= MAX_NODES) return null; // proved impossible!
  }

  // Posa rotation keeping index 0 fixed at su, searching for path of length h ending at sv.
  // Use deterministic PRNG
  let seed = (su * 10007 + sv * 31337 + h * 97 + deg * 13) | 1;
  function rand() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed;
  }

  const path = new Int32Array(h);
  const pos = new Int32Array(h);
  const maxRot = Math.max(2000, h * 60);

  for (let attempt = 0; attempt < maxRestarts; attempt++) {
    pos.fill(-1);
    path[0] = su;
    pos[su] = 0;
    let len = 1;

    function revSuffix(fromIdx) {
      let l = fromIdx, r = len - 1;
      while (l < r) {
        const vl = path[l], vr = path[r];
        path[l] = vr; path[r] = vl;
        pos[vr] = l; pos[vl] = r;
        l++; r--;
      }
    }

    let stuck = 0;
    for (let step = 0; step < maxRot; step++) {
      if (len === h) {
        if (path[h - 1] === sv) {
          if (verifyPath(path)) return Array.from(path).map(i => H.elements[i]);
        }
        // Try to rotate so sv becomes path[h-1]: if sv is at idx i > 0 and path[i-1] is adj to path[h-1]
        const iSv = pos[sv];
        const tail = path[h - 1];
        if (iSv > 0) {
          const prevSv = path[iSv - 1];
          let adjPrev = false;
          for (let j = 0; j < deg; j++) if (adj[tail * deg + j] === prevSv) { adjPrev = true; break; }
          if (adjPrev) {
            revSuffix(iSv);
            if (path[h - 1] === sv && verifyPath(path)) {
              return Array.from(path).map(i => H.elements[i]);
            }
          }
        }
        // Otherwise do a random Posa rotation keeping index 0 fixed (idx >= 1, so reverse from idx+1 >= 2)
        const rotCands = [];
        for (let j = 0; j < deg; j++) {
          const nb = adj[tail * deg + j];
          const pIdx = pos[nb];
          if (pIdx >= 0 && pIdx < h - 2) rotCands.push(pIdx + 1);
        }
        if (rotCands.length === 0) break;
        const pick = rotCands[rand() % rotCands.length];
        revSuffix(pick);
        continue;
      }

      // Try to extend from tail (avoiding sv until len === h - 1)
      const tail = path[len - 1];
      let bestNb = -1, bestScore = 1e9, ties = 0;
      for (let j = 0; j < deg; j++) {
        const nb = adj[tail * deg + j];
        if (pos[nb] !== -1) continue;
        if (nb === sv && len < h - 1) continue;
        let score = 0;
        for (let k = 0; k < deg; k++) {
          const nn = adj[nb * deg + k];
          if (pos[nn] === -1 && nn !== sv) score++;
        }
        if (score < bestScore) { bestScore = score; bestNb = nb; ties = 1; }
        else if (score === bestScore) { ties++; if (rand() % ties === 0) bestNb = nb; }
      }
      if (bestNb !== -1) {
        path[len] = bestNb;
        pos[bestNb] = len;
        len++;
        stuck = 0;
        continue;
      }

      // Cannot extend directly: Posa rotation keeping index 0 fixed
      stuck++;
      if (stuck > h * 6) break;
      const rotCands = [];
      for (let j = 0; j < deg; j++) {
        const nb = adj[tail * deg + j];
        const pIdx = pos[nb];
        if (pIdx >= 0 && pIdx < len - 2) {
          rotCands.push(pIdx + 1);
        }
      }
      if (rotCands.length === 0) break;
      // Prefer a rotation whose new tail has an unvisited neighbor
      let chosen = -1;
      for (let t = 0; t < rotCands.length; t++) {
        const newTail = path[rotCands[t]];
        for (let j = 0; j < deg; j++) {
          const nn = adj[newTail * deg + j];
          if (pos[nn] === -1 && (nn !== sv || len === h - 1)) { chosen = rotCands[t]; break; }
        }
        if (chosen !== -1 && (rand() % 3 === 0)) break;
      }
      if (chosen === -1) chosen = rotCands[rand() % rotCands.length];
      revSuffix(chosen);
    }
  }
  return null;
}

/**
 * Attempt to construct a 1-pass H-coset-lifted Hamiltonian Cycle in Cay(G, S),
 * where S_H = S \cap H generates H.
 * Returns { ok, cycle, cosetOrder, bridgeGens } or { ok: false, reason }.
 */
function construct1PassCosetLiftedCycle(G, H, S) {
  const S_H = S.filter(s => H.mask[s]);
  const genH = G.generateSubgroup(S_H);
  if (genH.size !== H.size) {
    return { ok: false, reason: 'S_cap_H_does_not_generate_H' };
  }
  const S_out = S.filter(s => !H.mask[s]);
  if (S_out.length === 0) return { ok: false, reason: 'no_bridge_gen' };

  const { cosets, cosetOf } = G.leftCosets(H);
  const m = cosets.length; // number of cosets
  const h = H.size;

  // Build coset adjacency multigraph: for each ordered pair (c1, c2), list of bridge pairs (x in c1, s in S_out, y = x*s in c2)
  const bridges = Array.from({ length: m }, () => Array.from({ length: m }, () => []));
  for (let c1 = 0; c1 < m; c1++) {
    for (const x of cosets[c1]) {
      for (const s of S_out) {
        const y = G.m(x, s);
        const c2 = cosetOf[y];
        if (c2 !== c1) {
          bridges[c1][c2].push({ x, s, y });
        }
      }
    }
  }

  // Check if Cay(H, S_H) is bipartite
  const color = new Map();
  let isBipartite = true;
  const q = [0];
  color.set(0, 0);
  while (q.length > 0 && isBipartite) {
    const u = q.shift();
    const cu = color.get(u);
    for (const s of S_H) {
      const v = G.m(u, s);
      if (!color.has(v)) {
        color.set(v, 1 - cu);
        q.push(v);
      } else if (color.get(v) === cu) {
        isBipartite = false;
        break;
      }
    }
  }
  // Color every vertex in G by its relative position inside its left coset gH (pick cosets[c][0] as base rep g_c)
  const cosetRep = cosets.map(c => c[0]);
  const vColor = new Int8Array(G.n);
  if (isBipartite) {
    for (let c = 0; c < m; c++) {
      const g = cosetRep[c];
      for (const hh of H.elements) {
        vColor[G.m(g, hh)] = color.get(hh);
      }
    }
  }

  // Find a Hamiltonian cycle in the coset quotient graph (with parity compatibility if bipartite and h is even!)
  // Note: if Cay(H, S_H) is bipartite of even order h, a Hamiltonian path from u to v in gH exists ONLY IF vColor[u] != vColor[v].
  const cosetAdj = Array.from({ length: m }, (_, c1) => {
    const nbs = [];
    for (let c2 = 0; c2 < m; c2++) {
      if (bridges[c1][c2].length > 0) nbs.push(c2);
    }
    return nbs;
  });

  // Try to find a valid coset Hamiltonian cycle + bridge choice + fiber paths
  const usedC = new Uint8Array(m);
  const cOrder = new Int32Array(m);
  cOrder[0] = 0;
  usedC[0] = 1;

  // For speed, find up to 20 distinct coset Hamiltonian cycles
  const cosetCycles = [];
  let dfsSteps = 0;
  function findCosetCycles(depth) {
    if (cosetCycles.length >= 25 || ++dfsSteps > 200000) return;
    const cur = cOrder[depth - 1];
    if (depth === m) {
      if (bridges[cur][0].length > 0) {
        cosetCycles.push(Array.from(cOrder));
      }
      return;
    }
    // Sort neighbors slightly differently to diversify
    const nbs = cosetAdj[cur];
    for (let i = 0; i < nbs.length; i++) {
      const nb = nbs[(i + dfsSteps) % nbs.length];
      if (!usedC[nb]) {
        usedC[nb] = 1;
        cOrder[depth] = nb;
        findCosetCycles(depth + 1);
        usedC[nb] = 0;
        if (cosetCycles.length >= 25) return;
      }
    }
  }
  findCosetCycles(1);

  // Cache Hamiltonian paths in H (translated via left multiplication by g_c^-1!)
  // Path from u to v in gH corresponds to path from 1 to u^-1 * v in H!
  const pathCache = new Map(); // key = u^-1 * v -> path in H starting at 0, or false
  function getFiberPath(u, v) {
    if (u === v) return null;
    const diff = G.m(G.inv[u], v);
    if (!H.mask[diff]) return null;
    if (isBipartite && color.get(diff) !== 1) return null; // must be opposite color for even-order bipartite H
    if (pathCache.has(diff)) {
      const base = pathCache.get(diff);
      if (!base) return null;
      return base.map(x => G.m(u, x));
    }
    const base = findHamiltonianPathInSubgroup(G, H, S_H, 0, diff);
    pathCache.set(diff, base || false);
    if (!base) return null;
    return base.map(x => G.m(u, x));
  }

  for (const cyc of cosetCycles) {
    // Choose bridges b_i from cyc[i] to cyc[(i+1)%m] such that entry u_i != exit v_i
    // and getFiberPath(u_i, v_i) exists.
    // Use backtracking over bridge choices for i = 0..m-1!
    const chosenBridges = new Array(m);
    let bSteps = 0;
    function pickBridges(i) {
      if (++bSteps > 5000) return false;
      const cFrom = cyc[i];
      const cTo = cyc[(i + 1) % m];
      const candList = bridges[cFrom][cTo];
      for (let j = 0; j < candList.length; j++) {
        const br = candList[j];
        if (i > 0) {
          const u_i = chosenBridges[i - 1].y;
          if (br.x === u_i) continue;
          if (!getFiberPath(u_i, br.x)) continue;
        }
        chosenBridges[i] = br;
        if (i === m - 1) {
          // Check coset 0: entry is br.y, exit is chosenBridges[0].x
          if (br.y !== chosenBridges[0].x && getFiberPath(br.y, chosenBridges[0].x)) {
            return true;
          }
        } else {
          if (pickBridges(i + 1)) return true;
        }
      }
      return false;
    }
    if (pickBridges(0)) {
      // Assemble full cycle!
      const fullCycle = [];
      for (let i = 0; i < m; i++) {
        const entry = chosenBridges[(i + m - 1) % m].y;
        const exit = chosenBridges[i].x;
        const seg = getFiberPath(entry, exit);
        if (!seg) return { ok: false, reason: 'internal_error' };
        for (const v of seg) fullCycle.push(v);
      }
      // Strictly verify the full cycle!
      if (fullCycle.length !== G.n) return { ok: false, reason: 'wrong_len' };
      const inS = new Uint8Array(G.n);
      for (const s of S) inS[s] = 1;
      const seen = new Uint8Array(G.n);
      for (let idx = 0; idx < G.n; idx++) {
        const a = fullCycle[idx], b = fullCycle[(idx + 1) % G.n];
        if (seen[a]) return { ok: false, reason: 'dup_vertex' };
        seen[a] = 1;
        if (!inS[G.m(G.inv[a], b)]) return { ok: false, reason: 'non_edge' };
      }
      return {
        ok: true,
        isBipartiteFiber: isBipartite,
        cosetCount: m,
        fiberOrder: h,
        cycle: fullCycle,
        cosetOrder: cyc
      };
    }
  }
  return { ok: false, reason: cosetCycles.length === 0 ? 'no_coset_ham_cycle' : 'no_compatible_bridges_or_fiber_paths', isBipartiteFiber: isBipartite };
}

// Measure coset transition profile of an existing Hamiltonian cycle with respect to H
function analyzeCycleInCosets(G, H, cycle) {
  const { cosets, cosetOf } = G.leftCosets(H);
  const m = cosets.length;
  const n = G.n;
  let transitions = 0;
  const segLengths = [];
  let curLen = 1;
  const cSeq = cycle.map(v => cosetOf[v]);
  // Find first transition so cyclic wrap doesn't split a segment
  let startIdx = 0;
  for (let i = 0; i < n; i++) {
    if (cSeq[i] !== cSeq[(i + n - 1) % n]) { startIdx = i; break; }
  }
  curLen = 1;
  for (let step = 1; step <= n; step++) {
    const prev = cSeq[(startIdx + step - 1) % n];
    const curr = cSeq[(startIdx + step) % n];
    if (step < n && curr === prev) {
      curLen++;
    } else {
      segLengths.push(curLen);
      if (step < n) {
        transitions++;
        curLen = 1;
      }
    }
  }
  // If entire cycle stayed in 1 coset (impossible for proper H), transitions = 0; else transitions = segLengths.length
  const numSegments = segLengths.length;
  const maxSeg = Math.max(...segLengths);
  const avgSeg = n / numSegments;
  const is1Pass = (numSegments === m && maxSeg === H.size);
  return {
    numCosets: m,
    fiberSize: H.size,
    numSegments,
    transitions: numSegments,
    revisitsPerCoset: numSegments / m,
    maxSeg,
    avgSeg: Number(avgSeg.toFixed(2)),
    is1Pass
  };
}

function analyzeGroup(certFile, expectedBorelOrder, q) {
  console.log(`\n=============================================================`);
  console.log(`Analyzing ${certFile} (PSL(2,${q}), expected Borel order ${expectedBorelOrder})`);
  console.log(`=============================================================`);
  const cert = loadCert(certFile);
  const G = new GroupFromCert(cert);

  const allSubs = G.findAllSubgroups();
  console.log(`Total subgroups of ${G.name}: ${allSubs.length}`);

  // Group subgroups into conjugacy classes
  const subClassMap = new Map();
  const visitedKey = new Set();
  const subClasses = [];
  for (const H of allSubs) {
    if (visitedKey.has(H.key)) continue;
    const cls = G.conjugacyClassOfSubgroup(H);
    for (const c of cls) visitedKey.add(c.key);
    const desc = G.describeSubgroup(H);
    const twoTrans = (H.size > 1 && H.size < G.n) ? G.is2Transitive(H) : false;
    subClasses.push({ rep: H, members: cls, count: cls.length, desc, is2Transitive: twoTrans });
  }
  subClasses.sort((a, b) => b.rep.size - a.rep.size);

  // Identify maximal subgroups
  const properSubs = allSubs.filter(H => H.size < G.n);
  const maximalKeys = new Set();
  for (const H of properSubs) {
    let isMax = true;
    for (const K of properSubs) {
      if (K.size > H.size && K.size % H.size === 0) {
        let sub = true;
        for (const x of H.elements) if (!K.mask[x]) { sub = false; break; }
        if (sub) { isMax = false; break; }
      }
    }
    if (isMax) maximalKeys.add(H.key);
  }

  console.log(`Subgroup conjugacy classes (${subClasses.length} total):`);
  const borelClasses = [];
  const maximalClasses = [];
  for (const sc of subClasses) {
    const isMax = maximalKeys.has(sc.rep.key);
    if (isMax) maximalClasses.push(sc);
    if (sc.rep.size === expectedBorelOrder) borelClasses.push(sc);
    if (isMax || sc.rep.size === expectedBorelOrder || sc.is2Transitive) {
      console.log(`  order=${sc.rep.size}, index=${sc.desc.index}, classCount=${sc.count}, max=${isMax}, 2-trans=${sc.is2Transitive}, type=${sc.desc.label}`);
    }
  }

  // All Borel subgroups (all conjugates in all Borel classes)
  const allBorels = borelClasses.flatMap((bc, idx) => bc.members.map(m => ({ H: m, classIdx: idx })));
  const canonicalBorel = allBorels[0].H;

  // Analyze every Aut(G)-orbit representative S
  const orbitReports = [];
  let borelGenCount = 0;
  let borelGen1PassSuccess = 0;
  let borelGen1PassFail = 0;
  let borelGenBipartiteFiberCount = 0;
  let anyMaximalGenCount = 0;
  let anyMaximal1PassSuccess = 0;
  let anyProperSubgroup1PassSuccess = 0;
  let cyclicOnlyRank2Count = 0;
  let cyclic1PassRank2Success = 0;
  let existingAlready1PassBorel = 0;

  // Breakdown by (rank, degree)
  const byRank = {};
  const maxTypeCounts = {};

  for (const orb of cert.orbits) {
    const S = orb.elements;
    const rank = orb.rank;
    const deg = orb.degree;
    if (!byRank[rank]) byRank[rank] = { total: 0, borelGen: 0, borel1Pass: 0, anyMaxGen: 0, anySub1Pass: 0 };
    byRank[rank].total++;

    // 1. Check Borel-generating hypothesis across ALL Borel conjugates
    let matchedBorel = null;
    let matchedBorelClassIdx = -1;
    let matchedBorelIntersectionSize = 0;
    for (const bObj of allBorels) {
      const S_B = S.filter(s => bObj.H.mask[s]);
      if (S_B.length === 0) continue;
      const gen = G.generateSubgroup(S_B);
      if (gen.size === bObj.H.size) {
        matchedBorel = bObj.H;
        matchedBorelClassIdx = bObj.classIdx;
        matchedBorelIntersectionSize = S_B.length;
        break;
      }
    }

    // 2. Check all maximal subgroups M with <S \cap M> = M
    const generatedMaximals = [];
    for (const mc of maximalClasses) {
      for (const M of mc.members) {
        const S_M = S.filter(s => M.mask[s]);
        if (S_M.length === 0) continue;
        const gen = G.generateSubgroup(S_M);
        if (gen.size === M.size) {
          generatedMaximals.push({ H: M, label: mc.desc.label, size: M.size, index: mc.desc.index, S_M_size: S_M.length });
          break; // one conjugate per conjugacy class suffices
        }
      }
    }

    // 3. Find largest proper subgroup H generated by a strict subset of atomic pairs of S
    const pairElems = orb.pairs.map(pid => G.pairs[pid]);
    const properGenSubs = [];
    // Enumerate all non-empty proper subsets of atomic pairs (rank <= 4 typically, at most 2^rank - 2 subsets)
    const numSubsets = (1 << rank) - 1;
    const seenSubKeys = new Set();
    for (let mask = 1; mask < numSubsets; mask++) {
      const subElems = [];
      for (let b = 0; b < rank; b++) {
        if (mask & (1 << b)) {
          for (const e of pairElems[b]) subElems.push(e);
        }
      }
      const H = G.generateSubgroup(subElems);
      if (H.size < G.n && H.size >= 2) {
        const key = H.elements.join(',');
        if (!seenSubKeys.has(key)) {
          seenSubKeys.add(key);
          properGenSubs.push({ H, desc: G.describeSubgroup(H), pairSubsetMask: mask });
        }
      }
    }
    properGenSubs.sort((a, b) => b.H.size - a.H.size);

    // 4. Analyze existing certified Hamiltonian cycle in G / B_q
    const refBorel = matchedBorel || canonicalBorel;
    const existingBorelProfile = analyzeCycleInCosets(G, refBorel, orb.hamiltonianCycle);
    if (existingBorelProfile.is1Pass) existingAlready1PassBorel++;

    // 5. Test 1-pass Borel Coset-Lifted Hamiltonian Cycle
    let borelLiftResult = null;
    if (matchedBorel) {
      borelGenCount++;
      byRank[rank].borelGen++;
      borelLiftResult = construct1PassCosetLiftedCycle(G, matchedBorel, S);
      if (borelLiftResult.isBipartiteFiber) borelGenBipartiteFiberCount++;
      if (borelLiftResult.ok) {
        borelGen1PassSuccess++;
        byRank[rank].borel1Pass++;
      } else {
        borelGen1PassFail++;
      }
    }

    // 6. Test 1-pass lifting over ANY generated maximal subgroup
    let maxLiftResult = null;
    if (generatedMaximals.length > 0) {
      anyMaximalGenCount++;
      byRank[rank].anyMaxGen++;
      for (const gm of generatedMaximals) {
        maxTypeCounts[gm.label] = (maxTypeCounts[gm.label] || 0) + 1;
      }
      if (borelLiftResult && borelLiftResult.ok) {
        maxLiftResult = { ok: true, label: G.describeSubgroup(matchedBorel).label, size: matchedBorel.size };
        anyMaximal1PassSuccess++;
      } else {
        for (const gm of generatedMaximals) {
          const res = construct1PassCosetLiftedCycle(G, gm.H, S);
          if (res.ok) {
            maxLiftResult = { ok: true, label: gm.label, size: gm.size };
            anyMaximal1PassSuccess++;
            break;
          }
        }
      }
    }

    // 7. Test 1-pass lifting over ANY proper generated subgroup H = <S_0> (largest first, including cyclic subgroups!)
    let anySubLiftResult = null;
    if (maxLiftResult && maxLiftResult.ok) {
      anySubLiftResult = maxLiftResult;
      anyProperSubgroup1PassSuccess++;
      byRank[rank].anySub1Pass++;
    } else {
      for (const ps of properGenSubs) {
        const res = construct1PassCosetLiftedCycle(G, ps.H, S);
        if (res.ok) {
          anySubLiftResult = { ok: true, label: ps.desc.label, size: ps.H.size, index: ps.desc.index };
          anyProperSubgroup1PassSuccess++;
          byRank[rank].anySub1Pass++;
          break;
        }
      }
    }

    if (rank === 2) {
      cyclicOnlyRank2Count++;
      if (anySubLiftResult && anySubLiftResult.ok) cyclic1PassRank2Success++;
    }

    orbitReports.push({
      id: orb.id,
      rank,
      degree: deg,
      orbitSize: orb.orbitSize,
      elemOrders: orb.pairs.map(pid => G.elemOrder[G.pairs[pid][0]]),
      borelGenerating: !!matchedBorel,
      borelClassIdx: matchedBorelClassIdx,
      borelIntersectionSize: matchedBorelIntersectionSize,
      borel1PassLift: borelLiftResult ? { ok: borelLiftResult.ok, reason: borelLiftResult.reason || null, isBipartiteFiber: !!borelLiftResult.isBipartiteFiber } : { ok: false, reason: 'not_borel_generating' },
      generatedMaximals: generatedMaximals.map(g => g.label),
      largestProperSubgroupSize: properGenSubs.length > 0 ? properGenSubs[0].H.size : 1,
      largestProperSubgroupLabel: properGenSubs.length > 0 ? properGenSubs[0].desc.label : 'trivial',
      anyProperSubgroup1Pass: anySubLiftResult ? { ok: true, label: anySubLiftResult.label, size: anySubLiftResult.size } : { ok: false },
      existingCycleBorelProfile: existingBorelProfile
    });
  }

  const totalOrbits = cert.orbits.length;
  const avgRevisitsAll = orbitReports.reduce((a, r) => a + r.existingCycleBorelProfile.revisitsPerCoset, 0) / totalOrbits;
  const avgSegAll = orbitReports.reduce((a, r) => a + r.existingCycleBorelProfile.avgSeg, 0) / totalOrbits;
  const borelGenReports = orbitReports.filter(r => r.borelGenerating);
  const nonBorelReports = orbitReports.filter(r => !r.borelGenerating);

  const summary = {
    groupName: G.name,
    pslLabel: `PSL(2,${q})`,
    order: G.n,
    q,
    borelOrder: expectedBorelOrder,
    borelIndex: q + 1,
    borelConjugacyClasses: borelClasses.map((bc, idx) => ({
      classIdx: idx,
      count: bc.count,
      is2Transitive: bc.is2Transitive,
      label: bc.desc.label
    })),
    maximalSubgroupClasses: maximalClasses.map(mc => ({
      size: mc.rep.size,
      index: mc.desc.index,
      count: mc.count,
      is2Transitive: mc.is2Transitive,
      label: mc.desc.label
    })),
    totalOrbits,
    totalMSGS: cert.enumeration.totalMSGS,
    borelGeneratingOrbits: borelGenCount,
    borelGeneratingFraction: Number((borelGenCount / totalOrbits).toFixed(4)),
    borelGeneratingBipartiteFiberOrbits: borelGenBipartiteFiberCount,
    borel1PassSuccess: borelGen1PassSuccess,
    borel1PassFail: borelGen1PassFail,
    anyMaximalGeneratingOrbits: anyMaximalGenCount,
    anyMaximal1PassSuccess,
    anyProperSubgroup1PassSuccess,
    anyProperSubgroup1PassFraction: Number((anyProperSubgroup1PassSuccess / totalOrbits).toFixed(4)),
    rank2Total: cyclicOnlyRank2Count,
    rank2Cyclic1PassSuccess: cyclic1PassRank2Success,
    existingCertAlready1PassBorel: existingAlready1PassBorel,
    existingCycleAvgRevisitsPerCoset: Number(avgRevisitsAll.toFixed(2)),
    existingCycleAvgSegLen: Number(avgSegAll.toFixed(2)),
    byRank,
    generatedMaximalTypeCounts: maxTypeCounts,
    borelGeneratingOrbitIds: borelGenReports.map(r => r.id),
    nonBorelOrbitCount: nonBorelReports.length,
    nonBorelRankDistribution: nonBorelReports.reduce((acc, r) => { acc[r.rank] = (acc[r.rank] || 0) + 1; return acc; }, {}),
    nonBorelFailedAny1PassIds: orbitReports.filter(r => !r.anyProperSubgroup1Pass.ok).map(r => ({
      id: r.id, rank: r.rank, deg: r.degree, orders: r.elemOrders, largestSub: r.largestProperSubgroupLabel
    }))
  };

  console.log(`\nSummary for ${G.name} (PSL(2,${q})):`);
  console.log(`  Total Aut-orbits: ${totalOrbits}`);
  console.log(`  Borel-generating orbits (<S cap B> = B): ${borelGenCount} / ${totalOrbits} (${(100 * borelGenCount / totalOrbits).toFixed(1)}%)`);
  console.log(`    of which bipartite Borel fiber: ${borelGenBipartiteFiberCount}`);
  console.log(`    1-pass Borel Coset-Lifted Hamiltonian Cycle SUCCESS: ${borelGen1PassSuccess} / ${borelGenCount} (FAIL: ${borelGen1PassFail})`);
  console.log(`  Any-maximal-generating orbits: ${anyMaximalGenCount} / ${totalOrbits} -> 1-pass lift success: ${anyMaximal1PassSuccess}`);
  console.log(`  ANY proper subgroup <S_0> 1-pass lift success: ${anyProperSubgroup1PassSuccess} / ${totalOrbits} (${(100 * anyProperSubgroup1PassSuccess / totalOrbits).toFixed(1)}%)`);
  console.log(`  Rank-2 orbits: ${cyclicOnlyRank2Count} total, 1-pass cyclic-coset lift success: ${cyclic1PassRank2Success}`);
  console.log(`  Existing Posa cycles in G/B_q: avg revisits/coset = ${summary.existingCycleAvgRevisitsPerCoset}, avg seg len = ${summary.existingCycleAvgSegLen}`);
  console.log(`  By rank:`, JSON.stringify(byRank));
  console.log(`  Orbits failing ANY proper-subgroup 1-pass lift (${summary.nonBorelFailedAny1PassIds.length}):`,
    summary.nonBorelFailedAny1PassIds.slice(0, 10));

  return { summary, orbitReports };
}

function main() {
  const t0 = Date.now();
  const resA5 = analyzeGroup('A5.json', 10, 5);
  const resPSL27 = analyzeGroup('PSL27.json', 21, 7);
  const resA6 = analyzeGroup('A6.json', 36, 9);

  const out = {
    generatedAt: new Date().toISOString(),
    elapsedMs: Date.now() - t0,
    groups: {
      A5: resA5,
      PSL27: resPSL27,
      A6: resA6
    }
  };

  const outPath = path.join(__dirname, 'coset_structure_results.json');
  fs.writeFileSync(outPath, JSON.stringify(out, null, 2));
  console.log(`\nSaved complete coset structure analysis results to ${outPath} in ${out.elapsedMs} ms.`);
}

main();
