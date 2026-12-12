'use strict';

/**
 * Fast Hamiltonian Cycle finder (Pósa rotation-extension + Warnsdorff + double-ended flips)
 * and strict independent verifier for undirected Cayley graphs Cay(G, S).
 */

function pairIdsToElements(G, pairIds) {
  const elems = [];
  for (let i = 0; i < pairIds.length; i++) {
    const p = G.pairs[pairIds[i]];
    elems.push(p.a);
    if (p.b !== p.a) elems.push(p.b);
  }
  elems.sort((a, b) => a - b);
  return elems;
}

function buildCayleyAdjacency(G, sElems) {
  const n = G.n;
  const mul = G.mul;
  const deg = sElems.length;
  const adj = new Uint16Array(n * deg);
  for (let v = 0; v < n; v++) {
    const vBase = v * n;
    const aBase = v * deg;
    for (let j = 0; j < deg; j++) {
      adj[aBase + j] = mul[vBase + sElems[j]];
    }
  }
  return { adj, deg };
}

/**
 * Strict independent verifier for a Hamiltonian cycle in Cay(G, S).
 */
function verifyHamiltonianCycle(G, pairIds, cycle) {
  const n = G.n;
  if (!cycle || cycle.length !== n) return { ok: false, reason: 'wrong length' };
  const sElems = pairIdsToElements(G, pairIds);
  const inS = new Uint8Array(n);
  for (const s of sElems) {
    if (s === 0) return { ok: false, reason: 'identity in S' };
    inS[s] = 1;
  }
  // Verify S is symmetric
  for (const s of sElems) {
    if (!inS[G.inv[s]]) return { ok: false, reason: 'S not symmetric' };
  }

  const seen = new Uint8Array(n);
  const mul = G.mul;
  const inv = G.inv;
  for (let i = 0; i < n; i++) {
    const u = cycle[i];
    if (u < 0 || u >= n || seen[u]) return { ok: false, reason: `duplicate/invalid vertex ${u}` };
    seen[u] = 1;
    const v = cycle[(i + 1) % n];
    const diff = mul[inv[u] * n + v];
    if (!inS[diff]) {
      return { ok: false, reason: `non-edge (${u}, ${v}), u^-1*v=${diff}` };
    }
  }
  return { ok: true };
}

/**
 * Find an explicit Hamiltonian cycle in Cay(G, S) where S is specified by pairIds.
 * Returns Array<number> of length G.n starting at 0, or null if not found within budget.
 */
function findHamiltonianCycle(G, pairIds, options = {}) {
  const n = G.n;
  const maxRestarts = options.maxRestarts || 300;
  const maxRotPerAttempt = options.maxRotPerAttempt || Math.max(4000, n * 30);

  const sElems = pairIdsToElements(G, pairIds);
  const { adj, deg } = buildCayleyAdjacency(G, sElems);

  // Fast adjacency membership helper
  function isAdj(u, v) {
    const base = u * deg;
    for (let j = 0; j < deg; j++) {
      if (adj[base + j] === v) return true;
    }
    return false;
  }

  const path = new Int32Array(n);
  const pos = new Int32Array(n);
  const tmpPath = new Int32Array(n);

  function countUnvis(v) {
    const base = v * deg;
    let c = 0;
    for (let j = 0; j < deg; j++) {
      if (pos[adj[base + j]] === -1) c++;
    }
    return c;
  }

  function hasUnvis(v) {
    const base = v * deg;
    for (let j = 0; j < deg; j++) {
      if (pos[adj[base + j]] === -1) return true;
    }
    return false;
  }

  function reverseSuffix(fromIdx, len) {
    let l = fromIdx;
    let r = len - 1;
    while (l < r) {
      const vl = path[l];
      const vr = path[r];
      path[l] = vr;
      path[r] = vl;
      pos[vr] = l;
      pos[vl] = r;
      l++;
      r--;
    }
  }

  // Deterministic xorshift32 PRNG
  let seed = (options.seed || 0x9e3779b9) >>> 0;
  function rand() {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return seed >>> 0;
  }

  for (let restart = 0; restart < maxRestarts; restart++) {
    pos.fill(-1);
    const startV = restart === 0 ? 0 : (rand() % n);
    path[0] = startV;
    pos[startV] = 0;
    let len = 1;
    let rotCount = 0;
    let lastEnd = -1;

    while (rotCount < maxRotPerAttempt) {
      if (len === n) {
        // Try to close the Hamiltonian path into a cycle!
        const vStart = path[0];
        const vEnd = path[n - 1];
        if (isAdj(vEnd, vStart)) {
          // Rotate cycle to start at vertex 0
          const idx0 = pos[0];
          const res = new Array(n);
          for (let i = 0; i < n; i++) res[i] = path[(idx0 + i) % n];
          return res;
        }
        // Check if a 1-step Pósa rotation closes the cycle immediately
        const base = vEnd * deg;
        let closeIdx = -1;
        let candCount = 0;
        let chosenIdx = -1;
        for (let j = 0; j < deg; j++) {
          const w = adj[base + j];
          const wi = pos[w];
          if (wi >= n - 2) continue;
          const newEnd = path[wi + 1];
          if (isAdj(newEnd, vStart)) {
            closeIdx = wi;
            break;
          }
          if (newEnd !== lastEnd || deg <= 2) {
            candCount++;
            if ((rand() % candCount) === 0) chosenIdx = wi;
          }
        }
        if (closeIdx !== -1) {
          reverseSuffix(closeIdx + 1, n);
          const idx0 = pos[0];
          const res = new Array(n);
          for (let i = 0; i < n; i++) res[i] = path[(idx0 + i) % n];
          return res;
        }
        if (chosenIdx === -1) {
          // Allow reversing back if no other option
          for (let j = 0; j < deg; j++) {
            const wi = pos[adj[base + j]];
            if (wi < n - 2) { chosenIdx = wi; break; }
          }
        }
        if (chosenIdx === -1) break;
        lastEnd = vEnd;
        reverseSuffix(chosenIdx + 1, n);
        rotCount++;
        if ((rotCount & 15) === 0) {
          // Flip entire path periodically to rotate from the other end
          reverseSuffix(0, n);
          lastEnd = -1;
        }
        continue;
      }

      // Path extension phase (len < n)
      const vEnd = path[len - 1];
      const base = vEnd * deg;

      // Try extending from vEnd using Warnsdorff's rule (random tie break)
      let bestU = -1;
      let bestDeg = 1e9;
      let tieCount = 0;
      for (let j = 0; j < deg; j++) {
        const u = adj[base + j];
        if (pos[u] !== -1) continue;
        const d = countUnvis(u);
        if (d < bestDeg) {
          bestDeg = d;
          bestU = u;
          tieCount = 1;
        } else if (d === bestDeg) {
          tieCount++;
          if ((rand() % tieCount) === 0) bestU = u;
        }
      }
      if (bestU !== -1) {
        path[len] = bestU;
        pos[bestU] = len;
        len++;
        lastEnd = -1;
        continue;
      }

      // Try extending from vStart by flipping path
      const vStart = path[0];
      if (hasUnvis(vStart)) {
        reverseSuffix(0, len);
        lastEnd = -1;
        continue;
      }

      // If path closes to a cycle (vEnd ~ vStart), open at any vertex with an unvisited neighbor!
      if (len >= 3 && isAdj(vEnd, vStart)) {
        let openI = -1;
        let openTies = 0;
        for (let i = 0; i < len; i++) {
          if (hasUnvis(path[i])) {
            openTies++;
            if ((rand() % openTies) === 0) openI = i;
          }
        }
        if (openI !== -1) {
          // Rotate cycle so path[openI] is at index len-1
          const shift = (openI + 1) % len;
          if (shift !== 0) {
            for (let i = 0; i < len; i++) {
              tmpPath[i] = path[(shift + i) % len];
            }
            for (let i = 0; i < len; i++) {
              const v = tmpPath[i];
              path[i] = v;
              pos[v] = i;
            }
          }
          lastEnd = -1;
          continue;
        }
      }

      // Pósa rotation on current path
      let extIdx = -1;
      let cycIdx = -1;
      let randIdx = -1;
      let randCount = 0;
      for (let j = 0; j < deg; j++) {
        const w = adj[base + j];
        const wi = pos[w];
        if (wi < 0 || wi >= len - 2) continue;
        const newEnd = path[wi + 1];
        if (hasUnvis(newEnd)) {
          extIdx = wi;
          break;
        }
        if (cycIdx === -1 && isAdj(newEnd, vStart)) {
          cycIdx = wi;
        }
        if (newEnd !== lastEnd) {
          randCount++;
          if ((rand() % randCount) === 0) randIdx = wi;
        }
      }

      const pick = extIdx !== -1 ? extIdx : (cycIdx !== -1 ? cycIdx : randIdx);
      if (pick === -1) {
        // Flip path and try once, or restart
        if ((rotCount & 1) === 0) {
          reverseSuffix(0, len);
          lastEnd = -1;
          rotCount++;
          continue;
        }
        break;
      }
      lastEnd = vEnd;
      reverseSuffix(pick + 1, len);
      rotCount++;
      if ((rotCount & 31) === 0) {
        reverseSuffix(0, len);
        lastEnd = -1;
      }
    }
  }

  return null;
}

module.exports = {
  pairIdsToElements,
  findHamiltonianCycle,
  verifyHamiltonianCycle,
};
