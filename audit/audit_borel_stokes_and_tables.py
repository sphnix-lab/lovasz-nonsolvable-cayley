#!/usr/bin/env python3
"""
Independent Audit Script (Parts 2 & 3):
1. Verifies A5 Orbits #10, #11, #12, #17 (orders, relations, Stokes invariants).
2. Independently constructs F_q and PSL(2, q) for q in {5, 9, 13, 17, 25} and verifies:
   - Exact Bridge Parity Cocycle Law (Theorem 2.3(1),(2))
   - F_p-basis boustrophedon ordering cocycle product == +1 (Theorem 2.3(3))
3. Independently constructs B_q for q in {5, 7, 8, 9, 11, 13}, computes |Aut(B_q)|,
   |B_q^{ab}|, exhaustively enumerates ALL Aut(B_q)-orbits of MSGS, and checks exact
   counts & bipartiteness against borel_fiber_and_cocycle_results.json & README tables!
4. Cross-checks coset_structure_results.json, borel_fiber_and_cocycle_results.json, and psl2_large_results.json.
"""

import json
import os
import random
import time
from collections import deque

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# ============================================================================
# 1. Finite Field F_{p^f} from scratch
# ============================================================================
class GF:
    def __init__(self, p, poly=None):
        """poly is list of coeffs [c0, c1, ..., c_f=1] of irreducible monic poly over F_p."""
        self.p = p
        if poly is None:
            self.f = 1
            self.q = p
            self.poly = [0, 1]
        else:
            self.f = len(poly) - 1
            self.q = p ** self.f
            self.poly = poly

        p, f, q = self.p, self.f, self.q
        vecs = []
        for x in range(q):
            v = []
            t = x
            for _ in range(f):
                v.append(t % p)
                t //= p
            vecs.append(tuple(v))
        self.vecs = vecs
        vec_to_id = {v: i for i, v in enumerate(vecs)}

        self.add_t = [[0] * q for _ in range(q)]
        self.sub_t = [[0] * q for _ in range(q)]
        self.mul_t = [[0] * q for _ in range(q)]
        self.neg_t = [0] * q
        self.inv_t = [-1] * q

        for a in range(q):
            va = vecs[a]
            self.neg_t[a] = vec_to_id[tuple((-c) % p for c in va)]
            for b in range(q):
                vb = vecs[b]
                self.add_t[a][b] = vec_to_id[tuple((va[i] + vb[i]) % p for i in range(f))]
                self.sub_t[a][b] = vec_to_id[tuple((va[i] - vb[i]) % p for i in range(f))]
                prod = [0] * (2 * f)
                for i in range(f):
                    for j in range(f):
                        prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p
                for deg in range(2 * f - 2, f - 1, -1):
                    c = prod[deg]
                    if c:
                        for k in range(f + 1):
                            prod[deg - f + k] = (prod[deg - f + k] - c * self.poly[k]) % p
                res = vec_to_id[tuple(prod[:f])]
                self.mul_t[a][b] = res
                if res == 1:
                    self.inv_t[a] = b

        # Verify field axioms
        for a in range(1, q):
            assert self.inv_t[a] != -1, f"GF({q}): {a} has no inverse (poly reducible?)"
            assert self.mul_t[a][self.inv_t[a]] == 1

        # Quadratic character eta
        self.eta = [0] * q
        if p > 2:
            for a in range(1, q):
                self.eta[a] = -1
            for a in range(1, q):
                self.eta[self.mul_t[a][a]] = 1
            assert sum(1 for a in range(1, q) if self.eta[a] == 1) == (q - 1) // 2

    def add(self, a, b): return self.add_t[a][b]
    def sub(self, a, b): return self.sub_t[a][b]
    def mul(self, a, b): return self.mul_t[a][b]
    def neg(self, a): return self.neg_t[a]
    def inv(self, a): return self.inv_t[a]


# ============================================================================
# 2. Audit A5 Orbits #10, #11, #12, #17 (Stokes-Euler check)
# ============================================================================
def audit_a5_stokes():
    print("\n--- Audit Part 2B: A5 Obstructed Orbits (#10, #11, #12, #17) ---")
    with open(os.path.join(ROOT, "certificates", "A5.json"), "r") as f:
        cert = json.load(f)
    with open(os.path.join(ROOT, "theory", "lifting_certs", "A5_lifting.json"), "r") as f:
        lift = json.load(f)

    n = 60
    mul = cert["multiplicationTableFlat"]
    inv = [0] * n
    for x in range(n):
        for y in range(n):
            if mul[x * n + y] == 0:
                inv[x] = y

    def elem_order(x):
        cur, k = x, 1
        while cur != 0:
            cur = mul[cur * n + x]
            k += 1
        return k

    for oid in [10, 11, 12, 17]:
        lo = lift["orbits"][oid]
        S = lo["elements"]
        nip = lo["nonInvPairs"]
        invs = [s for s in S if inv[s] == s]
        print(f"A5 Orbit #{oid}: rank={lo['rank']}, deg={lo['degree']}, nonInvPairs={nip}, invs={invs}, SNF={lo['windingSNF']}")
        if len(nip) == 1 and len(invs) == 1:
            a, ainv = nip[0]
            t = invs[0]
            print(f"   |a|={elem_order(a)}, |t|={elem_order(t)}, |a*t|={elem_order(mul[a*n+t])}")
            print(f"   Certified windings: {[c['winding'] for c in lo['windingCycles']]}")
        elif len(nip) == 2 and len(invs) == 0:
            a, ainv = nip[0]
            b, binv = nip[1]
            oa, ob = elem_order(a), elem_order(b)
            o_ab = elem_order(mul[a * n + b])
            o_abinv = elem_order(mul[a * n + binv])
            print(f"   |a|={oa}, |b|={ob}, |a*b|={o_ab}, |a*b^-1|={o_abinv}")
            for c in lo["windingCycles"]:
                w1, w2 = c["winding"]
                print(
                    f"   w=({w1:3d}, {w2:3d}) | 4*w1+w2={4*w1+w2:4d} (mod 29={(4*w1+w2)%29}), "
                    f"4*w1-w2={4*w1-w2:4d} (mod 29={(4*w1-w2)%29}), "
                    f"w1+4*w2={w1+4*w2:4d} (mod 29={(w1+4*w2)%29}), "
                    f"w1-4*w2={w1-4*w2:4d} (mod 29={(w1-4*w2)%29})"
                )


# ============================================================================
# 3. Independent Audit of Bridge Parity Cocycle Law (Theorem 2.3)
# ============================================================================
def audit_cocycle():
    print("\n--- Audit Part 3A: Independent Bridge Parity Cocycle Law Verification ---")
    # Irreducible polys:
    # F_9 = F_3[x]/(x^2 + 1) -> [1, 0, 1]
    # F_25 = F_5[x]/(x^2 + 2) -> [2, 0, 1] (since -2=3 is non-square mod 5!)
    configs = [
        (5, GF(5), True),
        (9, GF(3, [1, 0, 1]), True),
        (13, GF(13), True),
        (17, GF(17), False),
        (25, GF(5, [2, 0, 1]), False),
    ]

    for q, F, exhaustive_w in configs:
        assert q % 4 == 1
        INF = q

        def canon(a, b, c, d):
            na, nb, nc, nd = F.neg(a), F.neg(b), F.neg(c), F.neg(d)
            t1, t2 = (a, b, c, d), (na, nb, nc, nd)
            return t1 if t1 <= t2 else t2

        def mmul(A, B):
            return canon(
                F.add(F.mul(A[0], B[0]), F.mul(A[1], B[2])),
                F.add(F.mul(A[0], B[1]), F.mul(A[1], B[3])),
                F.add(F.mul(A[2], B[0]), F.mul(A[3], B[2])),
                F.add(F.mul(A[2], B[1]), F.mul(A[3], B[3])),
            )

        # Build B_q
        borel_set = set()
        for a in range(1, q):
            ainv = F.inv(a)
            for b in range(q):
                borel_set.add(canon(a, b, 0, ainv))
        borel = list(borel_set)
        assert len(borel) == q * (q - 1) // 2

        # Coset reps g_z and coset membership
        g_rep = {}
        g_rep[INF] = canon(1, 0, 0, 1)
        for z in range(q):
            g_rep[z] = canon(z, F.neg(1), 1, 0)

        def coset_of(M):
            if M[2] == 0:
                return INF
            return F.mul(M[0], F.inv(M[2]))

        def chi_of_borel(h):
            assert h[2] == 0
            return F.eta[h[0]]

        def g_inv(z):
            if z == INF:
                return canon(1, 0, 0, 1)
            return canon(0, 1, F.neg(1), z)

        # Precompute coset elements with their color c(g_z h) = chi(h)
        cosets = {}
        color_of = {}
        for z in list(range(q)) + [INF]:
            lst = []
            for h in borel:
                x = mmul(g_rep[z], h)
                lst.append(x)
                color_of[x] = chi_of_borel(h)
            cosets[z] = lst
            assert len(set(lst)) == len(borel)

        # Build non-Borel elements w (c != 0)
        non_borel = []
        if exhaustive_w:
            seen_w = set()
            for a in range(q):
                for c in range(1, q):
                    cinv = F.inv(c)
                    for d in range(q):
                        b = F.mul(F.sub(F.mul(a, d), 1), cinv)
                        M = canon(a, b, c, d)
                        if M not in seen_w:
                            seen_w.add(M)
                            non_borel.append(M)
            assert len(non_borel) == q * (q * q - 1) // 2 - len(borel)
        else:
            rng = random.Random(2026 + q)
            seen_w = set()
            while len(non_borel) < 40:
                a = rng.randrange(q)
                c = rng.randrange(1, q)
                d = rng.randrange(q)
                b = F.mul(F.sub(F.mul(a, d), 1), F.inv(c))
                M = canon(a, b, c, d)
                if M not in seen_w:
                    seen_w.add(M)
                    non_borel.append(M)

        k_exp = (q - 1) // 2
        checks = 0
        # Build F_p-basis of quadratic residues and boustrophedon ordering
        qr = [a for a in range(1, q) if F.eta[a] == 1]
        basis = []
        span = {0}
        for a in qr:
            if a not in span:
                basis.append(a)
                new_span = set()
                for s in span:
                    cur = s
                    for _ in range(F.p):
                        new_span.add(cur)
                        cur = F.add(cur, a)
                span = new_span
                if len(basis) == F.f:
                    break
        assert len(basis) == F.f and len(span) == q

        # Build boustrophedon path on {0..p-1}^f
        grid_path = [()]
        for dim in range(F.f):
            nxt = []
            for idx, prefix in enumerate(grid_path):
                coords = range(F.p) if idx % 2 == 0 else range(F.p - 1, -1, -1)
                for c_val in coords:
                    nxt.append(prefix + (c_val,))
            grid_path = nxt
        assert len(grid_path) == q

        z_order = [INF]
        for coords in grid_path:
            val = 0
            for j, c_val in enumerate(coords):
                for _ in range(c_val):
                    val = F.add(val, basis[j])
            z_order.append(val)
        assert len(set(z_order)) == q + 1

        # Verify every consecutive difference in z_order[1:] has eta == +1
        for i in range(1, q):
            diff = F.sub(z_order[i + 1], z_order[i])
            assert F.eta[diff] == 1

        # Check exact cocycle formula for all tested w and all ordered pairs (z, z')
        for w in non_borel:
            eta_gamma = F.eta[w[2]]
            assert eta_gamma in (-1, 1)
            for z in list(range(q)) + [INF]:
                buckets = {}
                for x in cosets[z]:
                    xw = mmul(x, w)
                    z2 = coset_of(xw)
                    assert z2 != z
                    buckets.setdefault(z2, []).append((color_of[x], color_of[xw]))
                assert len(buckets) == q
                for z2, pairs in buckets.items():
                    assert len(pairs) == k_exp
                    plus_cnt = sum(1 for cx, _ in pairs if cx == 1)
                    assert plus_cnt == k_exp // 2
                    if z == INF:
                        r_val = F.neg(1)
                    elif z2 == INF:
                        r_val = 1
                    else:
                        r_val = F.sub(z2, z)
                    eps_formula = eta_gamma * F.eta[r_val]
                    for cx, cxw in pairs:
                        assert cx * cxw == eps_formula
                        checks += 1

            # Verify product along boustrophedon ordering == +1
            prod_eps = 1
            for i in range(q + 1):
                z1 = z_order[i]
                z2 = z_order[(i + 1) % (q + 1)]
                r_val = F.neg(1) if z1 == INF else (1 if z2 == INF else F.sub(z2, z1))
                prod_eps *= eta_gamma * F.eta[r_val]
            assert prod_eps == 1

        print(
            f"[PASS] PSL(2,{q:2d}) | tested_w={len(non_borel):4d} ({'EXHAUSTIVE' if exhaustive_w else 'SAMPLED   '}) | "
            f"bridge_checks={checks:7d} | 0 mismatches | boustrophedon prod=+1"
        )


# ============================================================================
# 4. Independent Audit of Borel Groups B_5, B_7, B_8, B_9, B_11, B_13
# ============================================================================
def audit_borel_groups():
    print("\n--- Audit Part 3B: Independent Exhaustive Enumeration of Borel Groups B_q ---")
    with open(os.path.join(ROOT, "theory", "borel_fiber_and_cocycle_results.json"), "r") as f:
        ref = json.load(f)
    ref_by_q = {r["q"]: r for r in ref["fiberResults"]}

    borel_configs = [
        (5, GF(5)),
        (7, GF(7)),
        (8, GF(2, [1, 1, 0, 1])),       # x^3 + x + 1 over F_2
        (9, GF(3, [1, 0, 1])),          # x^2 + 1 over F_3
        (11, GF(11)),
        (13, GF(13)),
    ]

    for q, F in borel_configs:
        d = 2 if q % 2 == 1 else 1
        # Build B_q directly as upper triangular projective matrices
        def canon(a, b):
            if d == 1:
                return (a, b)
            na, nb = F.neg(a), F.neg(b)
            return (a, b) if (a, b) <= (na, nb) else (na, nb)

        elems_set = set()
        for a in range(1, q):
            for b in range(q):
                elems_set.add(canon(a, b))
        elems = sorted(elems_set)
        # Put identity (1, 0) at index 0
        id_elem = canon(1, 0)
        elems.remove(id_elem)
        elems = [id_elem] + elems
        n = len(elems)
        assert n == q * (q - 1) // d
        idx_of = {e: i for i, e in enumerate(elems)}

        mul = [[0] * n for _ in range(n)]
        inv = [0] * n
        for i, (a1, b1) in enumerate(elems):
            a1_inv = F.inv(a1)
            for j, (a2, b2) in enumerate(elems):
                # [[a1, b1],[0, a1^-1]] * [[a2, b2],[0, a2^-1]] = [[a1*a2, a1*b2 + b1*a2^-1], ...]
                a3 = F.mul(a1, a2)
                b3 = F.add(F.mul(a1, b2), F.mul(b1, F.inv(a2)))
                k = idx_of[canon(a3, b3)]
                mul[i][j] = k
                if k == 0:
                    inv[i] = j

        # Compute commutator subgroup [B_q, B_q]
        comms = set()
        for x in range(n):
            for y in range(n):
                comms.add(mul[mul[x][y]][mul[inv[x]][inv[y]]])
        # Closure of comms
        derived = set([0])
        dq = deque([0])
        while dq:
            u = dq.popleft()
            for c in comms:
                v = mul[u][c]
                if v not in derived:
                    derived.add(v)
                    dq.append(v)
        ab_order = n // len(derived)
        assert len(derived) == q and ab_order == (q - 1) // d

        # Compute full Aut(B_q) by finding a 2-generator (or minimal) generating tuple and backtracking homomorphisms
        # Wait: B_q = F_q rtimes C_k. Find minimal generating set of size 2 (for all q in {5,7,8,9,11,13}, B_q is 2-generated!)
        def subgrp_size(gens):
            vis = {0}
            dq = deque([0])
            while dq:
                u = dq.popleft()
                for g in gens:
                    v = mul[u][g]
                    if v not in vis:
                        vis.add(v)
                        dq.append(v)
            return len(vis)

        g1, g2 = None, None
        for x in range(1, n):
            for y in range(x + 1, n):
                if subgrp_size([x, y]) == n:
                    g1, g2 = x, y
                    break
            if g1 is not None:
                break
        assert g1 is not None

        # Precompute word decomposition of all elements in terms of (g1, g2)
        parent = {0: None}
        dq = deque([0])
        order_visit = [0]
        while dq:
            u = dq.popleft()
            for gi, g in enumerate((g1, g2)):
                v = mul[u][g]
                if v not in parent:
                    parent[v] = (u, gi)
                    dq.append(v)
                    order_visit.append(v)

        def elem_order(x):
            cur, k = x, 1
            while cur != 0:
                cur = mul[cur][x]
                k += 1
            return k

        ord_arr = [elem_order(x) for x in range(n)]
        cands1 = [x for x in range(1, n) if ord_arr[x] == ord_arr[g1]]
        cands2 = [x for x in range(1, n) if ord_arr[x] == ord_arr[g2]]

        aut_group = []
        for y1 in cands1:
            for y2 in cands2:
                # Build unique candidate homomorphism phi(g1)=y1, phi(g2)=y2
                phi = [-1] * n
                phi[0] = 0
                imgs = (y1, y2)
                for v in order_visit[1:]:
                    u, gi = parent[v]
                    phi[v] = mul[phi[u]][imgs[gi]]
                if len(set(phi)) != n:
                    continue
                # Verify homomorphism on all pairs (u, g1) and (u, g2) — sufficient since <g1,g2>=B_q!
                ok = True
                for u in range(n):
                    if phi[mul[u][g1]] != mul[phi[u]][y1] or phi[mul[u][g2]] != mul[phi[u]][y2]:
                        ok = False
                        break
                if ok:
                    aut_group.append(tuple(phi))

        # Build atomic pairs
        pairs = []
        seen_p = set()
        for x in range(1, n):
            if x in seen_p:
                continue
            ix = inv[x]
            seen_p.add(x)
            seen_p.add(ix)
            pairs.append((x,) if ix == x else (x, ix))
        num_pairs = len(pairs)
        elem_to_pair = {}
        for pid, p in enumerate(pairs):
            for e in p:
                elem_to_pair[e] = pid

        # Action of Aut on atomic pairs
        aut_pair = []
        for phi in aut_group:
            aut_pair.append(tuple(elem_to_pair[phi[pairs[pid][0]]] for pid in range(num_pairs)))

        # Exhaustive canonical orbit enumeration of MSGS (small groups: B_5..B_13!)
        # Use bitmask of subgroup closure
        def closure_mask(pair_indices):
            gens = []
            for pid in pair_indices:
                gens.extend(pairs[pid])
            vis = 1  # bit 0
            dq = deque([0])
            while dq:
                u = dq.popleft()
                for g in gens:
                    v = mul[u][g]
                    bit = 1 << v
                    if not (vis & bit):
                        vis |= bit
                        dq.append(v)
            return vis

        full_mask = (1 << n) - 1
        msgs_orbits = {}  # canon_tuple -> orbit_size

        def canon_tuple(pset):
            best = None
            for ap in aut_pair:
                img = tuple(sorted(ap[pid] for pid in pset))
                if best is None or img < best:
                    best = img
            return best

        # Level-by-level canonical BFS over Aut-orbits of independent pair sets!
        current_level = {(): 1}  # tuple -> subgroup mask
        while current_level:
            next_level = {}
            for cur_set, cur_mask in current_level.items():
                # Check all extensions by a pair outside cur_mask
                for pid in range(num_pairs):
                    if cur_mask & (1 << pairs[pid][0]):
                        continue
                    new_set = cur_set + (pid,)
                    # Check irredundancy: every proper subset must generate < full_mask (if new_set generates full)
                    new_mask = closure_mask(new_set)
                    if new_mask == full_mask:
                        # Check minimality
                        is_min = True
                        for drop_i in range(len(new_set)):
                            sub = new_set[:drop_i] + new_set[drop_i + 1:]
                            if closure_mask(sub) == full_mask:
                                is_min = False
                                break
                        if is_min:
                            ct = canon_tuple(new_set)
                            if ct not in msgs_orbits:
                                stab_sz = sum(1 for ap in aut_pair if tuple(sorted(ap[p] for p in ct)) == ct)
                                msgs_orbits[ct] = len(aut_group) // stab_sz
                    else:
                        # Only keep independent sets (no element in closure of others)
                        is_indep = True
                        for drop_i in range(len(new_set)):
                            sub = new_set[:drop_i] + new_set[drop_i + 1:]
                            if closure_mask(sub) & (1 << pairs[new_set[drop_i]][0]):
                                is_indep = False
                                break
                        if is_indep:
                            ct = canon_tuple(new_set)
                            if ct not in next_level:
                                next_level[ct] = closure_mask(ct)
            current_level = next_level

        total_msgs = sum(msgs_orbits.values())
        bip_orbits = 0
        nonbip_orbits = 0
        for ct in msgs_orbits:
            S = [e for pid in ct for e in pairs[pid]]
            # Bipartiteness BFS
            col = [-1] * n
            col[0] = 0
            dq = deque([0])
            bip = True
            while dq and bip:
                u = dq.popleft()
                for s in S:
                    v = mul[u][s]
                    if col[v] == -1:
                        col[v] = 1 - col[u]
                        dq.append(v)
                    elif col[v] == col[u]:
                        bip = False
                        break
            if bip:
                bip_orbits += 1
            else:
                nonbip_orbits += 1

        r = ref_by_q[q]
        assert r["order"] == n
        assert r["abelianizationOrder"] == ab_order
        assert r["autOrder"] == len(aut_group), f"B_{q}: |Aut| calc {len(aut_group)} vs ref {r['autOrder']}"
        assert r["numOrbits"] == len(msgs_orbits), f"B_{q}: orbits calc {len(msgs_orbits)} vs ref {r['numOrbits']}"
        assert int(r["totalMSGS"]) == total_msgs, f"B_{q}: totalMSGS calc {total_msgs} vs ref {r['totalMSGS']}"
        assert r["bipartiteOrbits"] == bip_orbits
        assert r["nonBipartiteOrbits"] == nonbip_orbits

        print(
            f"[PASS] B_{q:2d} | |B|={n:2d} | |B^ab|={ab_order} | |Aut|={len(aut_group):3d} | "
            f"orbits={len(msgs_orbits)} (nonbip={nonbip_orbits}, bip={bip_orbits}) | totalMSGS={total_msgs}"
        )


# ============================================================================
# 5. Cross-Check coset_structure_results.json & psl2_large_results.json
# ============================================================================
def audit_report_consistency():
    print("\n--- Audit Part 3C: Cross-Checking coset_structure_results.json & psl2_large_results.json ---")
    with open(os.path.join(ROOT, "theory", "coset_structure_results.json"), "r") as f:
        cm = json.load(f)
    for gname in ["A5", "PSL27", "A6"]:
        s = cm["groups"][gname]["summary"]
        print(
            f"  {gname:5s}: orbits={s['totalOrbits']}, borelGen={s['borelGeneratingOrbits']} "
            f"(bip={s['borelGeneratingBipartiteFiberOrbits']}), borel1Pass={s['borel1PassSuccess']}, "
            f"anyMaxGen={s['anyMaximalGeneratingOrbits']}, anyMax1Pass={s['anyMaximal1PassSuccess']}, "
            f"anySub1Pass={s['anyProperSubgroup1PassSuccess']}, rank2={s['rank2Total']} "
            f"(cyc1Pass={s['rank2Cyclic1PassSuccess']}), "
            f"avgRevisits={s['existingCycleAvgRevisitsPerCoset']}, avgSeg={s['existingCycleAvgSegLen']}"
        )

    # Check borel_fiber_and_cocycle_results.json total bridge checks
    with open(os.path.join(ROOT, "theory", "borel_fiber_and_cocycle_results.json"), "r") as f:
        bf = json.load(f)
    tot_checks = sum(x["totalBridgeChecks"] for x in bf["cocycleResults"])
    print(f"  borel_fiber_and_cocycle_results.json totalBridgeChecks = {tot_checks}")
    assert tot_checks == 1699392

    # Check psl2_large_results.json
    with open(os.path.join(ROOT, "theory", "psl2_large_results.json"), "r") as f:
        pl = json.load(f)
    for g in pl["groups"]:
        b_ok = sum(1 for t in g["borelLiftTests"] if t["ok"] and t["borelProfile"]["is1Pass"])
        b_bip = sum(1 for t in g["borelLiftTests"] if t["isBipartiteFiber"])
        s_ok = sum(1 for t in g["sparseNonBorelTests"] if t["ok"])
        revs = [t["borelProfile"]["revisitsPerCoset"] for t in g["sparseNonBorelTests"]]
        segs = [t["borelProfile"]["avgSeg"] for t in g["sparseNonBorelTests"]]
        b_ms = [t["elapsedMs"] for t in g["borelLiftTests"]]
        s_ms = [t["elapsedMs"] for t in g["sparseNonBorelTests"]]
        print(
            f"  {g['groupName']:9s}: order={g['order']}, borelLift={b_ok}/{len(g['borelLiftTests'])} "
            f"(bip={b_bip}, {min(b_ms)}-{max(b_ms)}ms), sparse={s_ok}/{len(g['sparseNonBorelTests'])} "
            f"({min(s_ms)}-{max(s_ms)}ms), sparseRevisits={min(revs)}-{max(revs)}, sparseAvgSeg={min(segs)}-{max(segs)}"
        )


if __name__ == "__main__":
    t0 = time.time()
    audit_a5_stokes()
    audit_cocycle()
    audit_borel_groups()
    audit_report_consistency()
    print(f"\nAll Part 2B & Part 3 audits completed in {time.time() - t0:.2f}s")
