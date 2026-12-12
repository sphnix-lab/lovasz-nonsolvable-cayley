'use strict';

/**
 * Finite group representation and exact structural algorithms.
 * Elements are integers 0..n-1 with 0 = identity.
 * mul is a flat Uint16Array of length n*n where mul[a*n + b] = a * b.
 */

class FiniteGroup {
  constructor(name, n, mul, meta = {}) {
    this.name = name;
    this.n = n;
    this.mul = mul instanceof Uint16Array ? mul : Uint16Array.from(mul);
    this.meta = meta;
    if (this.mul.length !== n * n) {
      throw new Error(`Invalid multiplication table length for ${name}`);
    }
    this._verifyAxioms();
    this._computeBasics();
  }

  _verifyAxioms() {
    const n = this.n;
    const mul = this.mul;
    // Identity = 0
    for (let x = 0; x < n; x++) {
      if (mul[x] !== x || mul[x * n] !== x) {
        throw new Error(`${this.name}: 0 is not identity at x=${x}`);
      }
    }
    // Inverses & Latin square property
    const inv = new Uint16Array(n);
    const seen = new Uint8Array(n);
    for (let a = 0; a < n; a++) {
      seen.fill(0);
      let foundInv = -1;
      const base = a * n;
      for (let b = 0; b < n; b++) {
        const c = mul[base + b];
        if (c >= n || seen[c]) {
          throw new Error(`${this.name}: row ${a} not a bijection`);
        }
        seen[c] = 1;
        if (c === 0) foundInv = b;
      }
      if (foundInv < 0) throw new Error(`${this.name}: no inverse for ${a}`);
      inv[a] = foundInv;
    }
    for (let a = 0; a < n; a++) {
      if (mul[inv[a] * n + a] !== 0) {
        throw new Error(`${this.name}: left/right inverse mismatch at ${a}`);
      }
    }
    // Associativity: (a*b)*c == a*(b*c)
    for (let a = 0; a < n; a++) {
      const aBase = a * n;
      for (let b = 0; b < n; b++) {
        const ab = mul[aBase + b];
        const abBase = ab * n;
        const bBase = b * n;
        for (let c = 0; c < n; c++) {
          if (mul[abBase + c] !== mul[aBase + mul[bBase + c]]) {
            throw new Error(`${this.name}: associativity failed at (${a},${b},${c})`);
          }
        }
      }
    }
    this.inv = inv;
  }

  _computeBasics() {
    const n = this.n;
    const mul = this.mul;
    const inv = this.inv;

    // Element orders
    const elemOrder = new Uint16Array(n);
    const orderDist = {};
    for (let x = 0; x < n; x++) {
      let cur = x;
      let ord = 1;
      while (cur !== 0) {
        cur = mul[cur * n + x];
        ord++;
      }
      elemOrder[x] = ord;
      orderDist[ord] = (orderDist[ord] || 0) + 1;
    }
    this.elemOrder = elemOrder;
    this.orderDist = orderDist;

    // Center Z(G)
    const center = [];
    for (let x = 0; x < n; x++) {
      let ok = true;
      const xBase = x * n;
      for (let y = 0; y < n; y++) {
        if (mul[xBase + y] !== mul[y * n + x]) {
          ok = false;
          break;
        }
      }
      if (ok) center.push(x);
    }
    this.center = center;

    // Conjugacy classes
    const visited = new Uint8Array(n);
    const conjClasses = [];
    const conjClassSize = new Uint16Array(n);
    for (let x = 0; x < n; x++) {
      if (visited[x]) continue;
      const cls = [];
      for (let g = 0; g < n; g++) {
        const c = mul[mul[g * n + x] * n + inv[g]];
        if (!visited[c]) {
          visited[c] = 1;
          cls.push(c);
        }
      }
      cls.sort((a, b) => a - b);
      conjClasses.push(cls);
      for (const c of cls) conjClassSize[c] = cls.length;
    }
    this.conjClasses = conjClasses;
    this.conjClassSize = conjClassSize;

    // Derived subgroup G' = <[a,b]>
    const commSet = new Uint8Array(n);
    const commGens = [];
    for (let a = 1; a < n; a++) {
      const ia = inv[a];
      for (let b = a + 1; b < n; b++) {
        const c = mul[mul[mul[ia * n + inv[b]] * n + a] * n + b];
        if (c !== 0 && !commSet[c]) {
          commSet[c] = 1;
          commGens.push(c);
        }
      }
    }
    this.derived = this.closureArray(commGens);

    // Atomic symmetric pairs p(x) = {x, x^-1} for x != 0
    const pairs = [];
    const elemToPair = new Int32Array(n).fill(-1);
    for (let x = 1; x < n; x++) {
      const ix = inv[x];
      if (x <= ix) {
        const id = pairs.length;
        pairs.push({ id, a: x, b: ix, size: x === ix ? 1 : 2 });
        elemToPair[x] = id;
        elemToPair[ix] = id;
      }
    }
    this.pairs = pairs;
    this.elemToPair = elemToPair;
  }

  /**
   * Closure of a list of elements as sorted array of integers.
   */
  closureArray(gens) {
    const n = this.n;
    const mul = this.mul;
    const inSub = new Uint8Array(n);
    const elems = [0];
    inSub[0] = 1;
    // Include inverses to ensure subgroup closure cleanly
    const stepGens = [];
    const seenGen = new Uint8Array(n);
    for (const g of gens) {
      if (g !== 0 && !seenGen[g]) {
        seenGen[g] = 1;
        stepGens.push(g);
      }
    }
    let head = 0;
    while (head < elems.length) {
      const x = elems[head++];
      const xBase = x * n;
      for (let i = 0; i < stepGens.length; i++) {
        const y = mul[xBase + stepGens[i]];
        if (!inSub[y]) {
          inSub[y] = 1;
          elems.push(y);
        }
      }
    }
    elems.sort((a, b) => a - b);
    return elems;
  }

  /**
   * Bitset helpers for subsets of 0..n-1.
   */
  bitsetWords() {
    return (this.n + 31) >>> 5;
  }

  closureBitsetFromGens(gens) {
    const n = this.n;
    const mul = this.mul;
    const words = this.bitsetWords();
    const bits = new Uint32Array(words);
    bits[0] = 1;
    const elems = [0];
    let head = 0;
    const gLen = gens.length;
    while (head < elems.length) {
      const x = elems[head++];
      const xBase = x * n;
      for (let i = 0; i < gLen; i++) {
        const y = mul[xBase + gens[i]];
        const w = y >>> 5;
        const mask = 1 << (y & 31);
        if ((bits[w] & mask) === 0) {
          bits[w] |= mask;
          elems.push(y);
        }
      }
    }
    return { bits, size: elems.length, elems };
  }

  /**
   * Check if subgroup (sorted array) is normal in G.
   */
  isNormal(subElems) {
    const n = this.n;
    const mul = this.mul;
    const inv = this.inv;
    const inSub = new Uint8Array(n);
    for (const x of subElems) inSub[x] = 1;
    for (let g = 1; g < n; g++) {
      const ig = inv[g];
      for (let i = 0; i < subElems.length; i++) {
        const c = mul[mul[g * n + subElems[i]] * n + ig];
        if (!inSub[c]) return false;
      }
    }
    return true;
  }

  /**
   * Exact enumeration of ALL conjugacy classes of subgroups of G,
   * ALL maximal subgroups of G, and the EXACT Frattini subgroup Phi(G).
   * Guaranteed 100% complete by induction on subgroup order.
   */
  computeSubgroupStructure() {
    if (this._subStruct) return this._subStruct;
    const n = this.n;
    const mul = this.mul;
    const inv = this.inv;
    const words = this.bitsetWords();

    // Helper: serialize bitset to string key
    const bitsKey = (bits) => {
      let s = '';
      for (let i = 0; i < words; i++) {
        s += (bits[i] >>> 0).toString(36) + ',';
      }
      return s;
    };

    // Helper: conjugate a subgroup bitset by g (g * H * g^-1)
    const conjBits = (elems, g) => {
      const res = new Uint32Array(words);
      const gBase = g * n;
      const ig = inv[g];
      for (let i = 0; i < elems.length; i++) {
        const c = mul[mul[gBase + elems[i]] * n + ig];
        res[c >>> 5] |= 1 << (c & 31);
      }
      return res;
    };

    // Helper: compare two bitsets lexicographically
    const cmpBits = (a, b) => {
      for (let i = 0; i < words; i++) {
        const au = a[i] >>> 0;
        const bu = b[i] >>> 0;
        if (au !== bu) return au < bu ? -1 : 1;
      }
      return 0;
    };

    // Canonicalize subgroup conjugacy class: min bitset over all conjugates
    const canonicalConj = (elems) => {
      let best = null;
      for (let g = 0; g < n; g++) {
        const cb = conjBits(elems, g);
        if (best === null || cmpBits(cb, best) < 0) {
          best = cb;
        }
      }
      return best;
    };

    const classMap = new Map(); // canonKey -> { gens, bits, elems, size, isMaximal }
    const queue = [];

    const triv = this.closureBitsetFromGens([]);
    const trivKey = bitsKey(triv.bits);
    const trivNode = { gens: [], bits: triv.bits, elems: triv.elems, size: 1, isMaximal: false };
    classMap.set(trivKey, trivNode);
    queue.push(trivNode);

    let qIdx = 0;
    while (qIdx < queue.length) {
      const H = queue[qIdx++];
      if (H.size === n) continue;
      // Try adding one element from each right coset of H (Wait: H is subgroup, if g2 in H*g1, <H, g2> = <H, g1>!)
      const tried = new Uint8Array(n);
      for (const e of H.elems) tried[e] = 1;
      let hasProperSupergroup = false;

      for (let g = 1; g < n; g++) {
        if (tried[g]) continue;
        // Mark entire coset H*g (and g*H? <H, h*g> = <H, g>, also <H, g*h> = <H, g>)
        for (let i = 0; i < H.elems.length; i++) {
          tried[mul[H.elems[i] * n + g]] = 1;
          tried[mul[g * n + H.elems[i]]] = 1;
        }
        const newGens = H.gens.concat(g);
        const K = this.closureBitsetFromGens(newGens);
        if (K.size === n) continue;
        hasProperSupergroup = true;
        // Also mark all elements of K as tried (if x in K \ H, <H, x> <= K; wait: <H, x> could be a STRICTLY SMALLER proper supergroup of H! So do NOT mark K \ (H*g U g*H) as tried!)
        const canon = canonicalConj(K.elems);
        const key = bitsKey(canon);
        if (!classMap.has(key)) {
          // Minimize generating set if helpful? newGens has length <= log2(n) already!
          const node = { gens: newGens, bits: K.bits, elems: K.elems, size: K.size, isMaximal: false };
          classMap.set(key, node);
          queue.push(node);
        }
      }
      if (!hasProperSupergroup) {
        H.isMaximal = true;
      }
    }

    // Expand all maximal subgroup classes into ALL distinct maximal subgroups
    const maximalSubgroups = [];
    const maxClasses = [];
    for (const node of classMap.values()) {
      if (!node.isMaximal) continue;
      const seenConj = new Set();
      const clsSubs = [];
      for (let g = 0; g < n; g++) {
        const cb = conjBits(node.elems, g);
        const k = bitsKey(cb);
        if (!seenConj.has(k)) {
          seenConj.add(k);
          clsSubs.push(cb);
          maximalSubgroups.push({ bits: cb, size: node.size });
        }
      }
      maxClasses.push({ size: node.size, index: n / node.size, count: clsSubs.length });
    }

    // Exact Frattini subgroup = intersection of ALL maximal subgroups
    const phiBits = new Uint32Array(words);
    if (maximalSubgroups.length === 0) {
      // Only trivial group has no maximal subgroups
      phiBits[0] = 1;
    } else {
      phiBits.set(maximalSubgroups[0].bits);
      for (let i = 1; i < maximalSubgroups.length; i++) {
        const b = maximalSubgroups[i].bits;
        for (let w = 0; w < words; w++) phiBits[w] &= b[w];
      }
    }
    const frattini = [];
    for (let x = 0; x < n; x++) {
      if ((phiBits[x >>> 5] & (1 << (x & 31))) !== 0) frattini.push(x);
    }

    this._subStruct = {
      numSubgroupClasses: classMap.size,
      maxClasses,
      maximalSubgroups,
      frattini,
      phiBits,
    };
    return this._subStruct;
  }

  /**
   * Build the quotient group G / N for a normal subgroup N (sorted array with 0 in N).
   * Returns { quotient: FiniteGroup, proj: Uint16Array(n), cosets: Array<Array<number>> }.
   */
  quotientBy(normalSub) {
    if (!this.isNormal(normalSub)) {
      throw new Error(`${this.name}: subgroup of size ${normalSub.length} is not normal`);
    }
    const n = this.n;
    const mul = this.mul;
    const proj = new Uint16Array(n);
    const assigned = new Uint8Array(n);
    const cosets = [];
    for (let x = 0; x < n; x++) {
      if (assigned[x]) continue;
      const cid = cosets.length;
      const coset = [];
      for (const h of normalSub) {
        const y = mul[x * n + h];
        assigned[y] = 1;
        proj[y] = cid;
        coset.push(y);
      }
      coset.sort((a, b) => a - b);
      cosets.push(coset);
    }
    const qn = cosets.length;
    const qMul = new Uint16Array(qn * qn);
    for (let i = 0; i < qn; i++) {
      const ri = cosets[i][0];
      for (let j = 0; j < qn; j++) {
        const rj = cosets[j][0];
        qMul[i * qn + j] = proj[mul[ri * n + rj]];
      }
    }
    const quotient = new FiniteGroup(`${this.name}/N${normalSub.length}`, qn, qMul);
    return { quotient, proj, cosets };
  }

  invariantsSummary() {
    const sub = this.computeSubgroupStructure();
    const classSizes = this.conjClasses.map(c => c.length).sort((a, b) => a - b);
    return {
      name: this.name,
      order: this.n,
      centerOrder: this.center.length,
      derivedOrder: this.derived.length,
      abelianizationOrder: this.n / this.derived.length,
      frattiniOrder: sub.frattini.length,
      numPairs: this.pairs.length,
      numConjClasses: this.conjClasses.length,
      conjClassSizes: classSizes,
      orderDist: this.orderDist,
      numSubgroupClasses: sub.numSubgroupClasses,
      numMaximalSubgroups: sub.maximalSubgroups.length,
      maxSubgroupSummary: sub.maxClasses.sort((a, b) => a.index - b.index || a.count - b.count),
    };
  }
}

/**
 * Construct a FiniteGroup from a set of permutation generators on 0..deg-1
 * (or any object generators with multiply/key functions).
 */
function buildGroupFromGenerators(name, identityObj, genObjs, mulFn, keyFn) {
  const keyToId = new Map();
  const objs = [identityObj];
  keyToId.set(keyFn(identityObj), 0);

  let head = 0;
  while (head < objs.length) {
    const cur = objs[head++];
    for (let i = 0; i < genObjs.length; i++) {
      const nxt = mulFn(cur, genObjs[i]);
      const k = keyFn(nxt);
      if (!keyToId.has(k)) {
        keyToId.set(k, objs.length);
        objs.push(nxt);
      }
    }
  }
  const n = objs.length;
  const mul = new Uint16Array(n * n);
  for (let a = 0; a < n; a++) {
    const oa = objs[a];
    const base = a * n;
    for (let b = 0; b < n; b++) {
      const prod = mulFn(oa, objs[b]);
      const id = keyToId.get(keyFn(prod));
      if (id === undefined) {
        throw new Error(`Closure error in ${name}`);
      }
      mul[base + b] = id;
    }
  }
  return new FiniteGroup(name, n, mul, { elements: objs });
}

function buildPermGroup(name, deg, perms) {
  const id = Array.from({ length: deg }, (_, i) => i);
  const mulFn = (p, q) => {
    const r = new Array(deg);
    for (let i = 0; i < deg; i++) r[i] = p[q[i]];
    return r;
  };
  const keyFn = (p) => p.join(',');
  return buildGroupFromGenerators(name, id, perms, mulFn, keyFn);
}

function directProduct(name, G, H) {
  const ng = G.n;
  const nh = H.n;
  const n = ng * nh;
  const mul = new Uint16Array(n * n);
  for (let g1 = 0; g1 < ng; g1++) {
    for (let h1 = 0; h1 < nh; h1++) {
      const a = g1 * nh + h1;
      const aBase = a * n;
      for (let g2 = 0; g2 < ng; g2++) {
        const g3 = G.mul[g1 * ng + g2] * nh;
        for (let h2 = 0; h2 < nh; h2++) {
          const b = g2 * nh + h2;
          mul[aBase + b] = g3 + H.mul[h1 * nh + h2];
        }
      }
    }
  }
  return new FiniteGroup(name, n, mul);
}

function cyclicGroup(m) {
  const mul = new Uint16Array(m * m);
  for (let a = 0; a < m; a++) {
    for (let b = 0; b < m; b++) {
      mul[a * m + b] = (a + b) % m;
    }
  }
  return new FiniteGroup(`C_${m}`, m, mul);
}

module.exports = {
  FiniteGroup,
  buildGroupFromGenerators,
  buildPermGroup,
  directProduct,
  cyclicGroup,
};
