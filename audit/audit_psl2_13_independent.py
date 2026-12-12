#!/usr/bin/env python3
"""
Independent End-to-End Verification of Theorem A Deterministic 1-Pass Borel Lifting
on PSL(2, 13) (order 1,092, |B_13|=78, index 14, k=6) for BOTH bipartite cubic (6,2)
and bipartite quartic (6,6) fibers, plus non-bipartite PSL(2, 11) (order 660).
ZERO imports from src/ or theory/.
"""

import random
import time
from collections import deque


def build_psl2_p(p):
    inv_f = [0] * p
    for a in range(1, p):
        inv_f[a] = pow(a, p - 2, p)

    def canon(a, b, c, d):
        t1 = (a % p, b % p, c % p, d % p)
        t2 = ((-a) % p, (-b) % p, (-c) % p, (-d) % p)
        return t1 if t1 <= t2 else t2

    mats = []
    m2id = {}

    def add(a, b, c, d):
        m = canon(a, b, c, d)
        if m not in m2id:
            m2id[m] = len(mats)
            mats.append(m)

    # Identity and Borel B_p first
    add(1, 0, 0, 1)
    for a in range(1, p):
        for b in range(p):
            add(a, b, 0, inv_f[a])
    borel_n = len(mats)

    for a in range(p):
        for c in range(1, p):
            ic = inv_f[c]
            for d in range(p):
                b = ((a * d - 1) * ic) % p
                add(a, b, c, d)

    n = len(mats)
    assert n == p * (p * p - 1) // 2

    def mul(i, j):
        a1, b1, c1, d1 = mats[i]
        a2, b2, c2, d2 = mats[j]
        return m2id[canon(a1 * a2 + b1 * c2, a1 * b2 + b1 * d2, c1 * a2 + d1 * c2, c1 * b2 + d1 * d2)]

    inv_g = [m2id[canon(d, -b, -c, a)] for (a, b, c, d) in mats]
    INF = p
    coset_of = [INF if c == 0 else (a * inv_f[c]) % p for (a, b, c, d) in mats]
    cosets = {z: [] for z in list(range(p)) + [INF]}
    for i in range(n):
        cosets[coset_of[i]].append(i)
    g_rep = {INF: 0}
    for z in range(p):
        g_rep[z] = m2id[canon(z, -1, 1, 0)]

    def elem_ord(x):
        cur, k = x, 1
        while cur != 0:
            cur = mul(cur, x)
            k += 1
        return k

    ords = [elem_ord(i) for i in range(n)]
    return n, borel_n, mats, mul, inv_g, coset_of, cosets, g_rep, ords


def find_fiber_path(h, mul, S_B, target, seed=1):
    adj = [[mul(v, s) for s in S_B] for v in range(h)]
    N = h + 1
    adjN = [a[:] for a in adj] + [[0, target]]
    adjN[0].append(h)
    adjN[target].append(h)
    adjN_set = [set(a) for a in adjN]
    adj_set = [set(a) for a in adj]
    rng = random.Random(seed)

    for attempt in range(200):
        start = h if attempt == 0 else rng.randrange(N)
        path = [start]
        pos = [-1] * N
        pos[start] = 0
        last_end = -1

        def rev(fr):
            l, r = fr, len(path) - 1
            while l < r:
                vl, vr = path[l], path[r]
                path[l], path[r] = vr, vl
                pos[vr], pos[vl] = l, r
                l += 1; r -= 1

        for rot in range(N * 60):
            if len(path) == N:
                if path[0] in adjN_set[path[-1]]:
                    ih = pos[h]
                    res = [path[(ih + k) % N] for k in range(1, N)]
                    if res[0] == target: res.reverse()
                    if res[0] == 0 and res[-1] == target and len(set(res)) == h:
                        if all(res[i+1] in adj_set[res[i]] for i in range(h - 1)):
                            return res
                cands = []
                close_i = -1
                for nb in adjN[path[-1]]:
                    wi = pos[nb]
                    if wi >= N - 2: continue
                    ne = path[wi + 1]
                    if path[0] in adjN_set[ne]: close_i = wi; break
                    if ne != last_end: cands.append(wi)
                if close_i != -1:
                    rev(close_i + 1)
                    ih = pos[h]
                    res = [path[(ih + k) % N] for k in range(1, N)]
                    if res[0] == target: res.reverse()
                    if res[0] == 0 and res[-1] == target and len(set(res)) == h:
                        if all(res[i+1] in adj_set[res[i]] for i in range(h - 1)):
                            return res
                if not cands: cands = [pos[nb] for nb in adjN[path[-1]] if pos[nb] < N - 2]
                if not cands: break
                last_end = path[-1]; rev(rng.choice(cands) + 1)
                if (rot & 15) == 0: rev(0); last_end = -1
                continue

            ve = path[-1]
            unvis = [u for u in adjN[ve] if pos[u] == -1]
            if unvis:
                u = min(unvis, key=lambda x: (sum(1 for w in adjN[x] if pos[w] == -1), rng.random()))
                pos[u] = len(path); path.append(u); last_end = -1; continue
            if any(pos[u] == -1 for u in adjN[path[0]]):
                rev(0); last_end = -1; continue
            if len(path) >= 3 and path[0] in adjN_set[ve]:
                oc = [i for i, v in enumerate(path) if any(pos[u] == -1 for u in adjN[v])]
                if oc:
                    sh = (rng.choice(oc) + 1) % len(path)
                    path = path[sh:] + path[:sh]
                    for i, v in enumerate(path): pos[v] = i
                    last_end = -1; continue
            ext, rotc = [], []
            for nb in adjN[ve]:
                wi = pos[nb]
                if 0 <= wi < len(path) - 2:
                    ne = path[wi + 1]
                    if any(pos[u] == -1 for u in adjN[ne]): ext.append(wi)
                    if ne != last_end: rotc.append(wi)
            if ext: last_end = ve; rev(rng.choice(ext) + 1)
            elif rotc: last_end = ve; rev(rng.choice(rotc) + 1)
            else: rev(0); last_end = -1
            if (rot & 31) == 0: rev(0); last_end = -1
    return None


def test_psl2_lift(p, test_specs):
    t0 = time.time()
    n, h, mats, mul, inv_g, coset_of, cosets, g_rep, ords = build_psl2_p(p)
    k_exp = (p - 1) // 2
    INF = p
    z_order = [INF] + list(range(p))
    m = p + 1

    def sub_sz(gens):
        vis = {0}; dq = deque([0])
        while dq:
            u = dq.popleft()
            for g in gens:
                v = mul(u, g)
                if v not in vis: vis.add(v); dq.append(v)
        return len(vis)

    def sym(gens):
        s = set()
        for g in gens:
            if g != 0: s.add(g); s.add(inv_g[g])
        return sorted(s)

    borel_by_ord = {}
    out_by_ord = {}
    for i in range(1, n):
        d = borel_by_ord if i < h else out_by_ord
        d.setdefault(ords[i], []).append(i)

    rng = random.Random(777 + p)
    for label, o1, o2, ow, expect_bip in test_specs:
        # Pick random MSGS matching orders
        while True:
            b1 = rng.choice(borel_by_ord[o1])
            b2 = rng.choice(borel_by_ord[o2])
            S_B = sym([b1, b2])
            if sub_sz(S_B) != h: continue
            w = rng.choice(out_by_ord[ow])
            S = sym([b1, b2, w])
            # Check minimality
            pairs = []
            seen = set()
            for x in S:
                if x not in seen:
                    ix = inv_g[x]; seen.add(x); seen.add(ix)
                    pairs.append([x] if ix == x else [x, ix])
            if sub_sz(S) == n and all(sub_sz([e for j, pr in enumerate(pairs) if j != i for e in pr]) < n for i in range(len(pairs))):
                break

        # Check bipartiteness of Cay(B_p, S_B)
        colB = [-1] * h; colB[0] = 0; dq = deque([0]); is_bip = True
        while dq and is_bip:
            u = dq.popleft()
            for s in S_B:
                v = mul(u, s)
                if colB[v] == -1: colB[v] = 1 - colB[u]; dq.append(v)
                elif colB[v] == colB[u]: is_bip = False; break
        assert is_bip == expect_bip

        vcol = [0] * n
        if is_bip:
            for z in z_order:
                gz = g_rep[z]
                for xh in range(h):
                    vcol[mul(gz, xh)] = colB[xh]

        # Build bridge sets
        bsets = []
        for i in range(m):
            c1, c2 = z_order[i], z_order[(i + 1) % m]
            brs = [(x, mul(x, w)) for x in cosets[c1] if coset_of[mul(x, w)] == c2]
            assert len(brs) == k_exp
            bsets.append(brs)

        chosen = [None] * m
        if is_bip:
            chosen[0] = next(b for b in bsets[0] if vcol[b[0]] == 0)
            for i in range(1, m):
                ui = chosen[i - 1][1]
                chosen[i] = next(b for b in bsets[i] if vcol[b[0]] == 1 - vcol[ui])
            assert vcol[chosen[m - 1][1]] == 1 - vcol[chosen[0][0]]
        else:
            chosen[0] = bsets[0][0]
            for i in range(1, m - 1):
                ui = chosen[i - 1][1]
                chosen[i] = next(b for b in bsets[i] if b[0] != ui)
            u_last = chosen[m - 2][1]
            v0 = chosen[0][0]
            chosen[m - 1] = next(b for b in bsets[m - 1] if b[0] != u_last and b[1] != v0)

        # Lift fiber paths and verify entire Hamiltonian cycle!
        cycle = []
        for i in range(m):
            ui = chosen[(i - 1) % m][1]
            vi = chosen[i][0]
            diff = mul(inv_g[ui], vi)
            assert 0 < diff < h
            fp = find_fiber_path(h, mul, S_B, diff, seed=i * 101 + p)
            assert fp is not None
            for xh in fp:
                cycle.append(mul(ui, xh))

        # Independent full verification of cycle of length n!
        Sset = set(S)
        assert len(cycle) == n and len(set(cycle)) == n
        for i in range(n):
            step = mul(inv_g[cycle[i]], cycle[(i + 1) % n])
            assert step in Sset
        # Verify 1-pass property (exactly m coset segments of length h)
        segs = 0
        for i in range(n):
            if coset_of[cycle[i]] != coset_of[cycle[(i + 1) % n]]:
                segs += 1
        assert segs == m
        print(f"[PASS] PSL(2,{p}) | {label:22s} | deg={len(S)} fiberDeg={len(S_B)} bip={is_bip} | verified 1-pass {n}-cycle!")


if __name__ == "__main__":
    test_psl2_lift(11, [
        ("B11_(5,5)+inv", 5, 5, 2, False),
        ("B11_(5,5)+ord3", 5, 5, 3, False),
    ])
    test_psl2_lift(13, [
        ("B13_BIP_(6,6)+inv", 6, 6, 2, True),
        ("B13_BIP_CUBIC_(6,2)+o3", 6, 2, 3, True),
        ("B13_NONBIP_CUBIC_(3,2)", 3, 2, 6, False),
    ])
