#!/usr/bin/env python3
"""
Independent Cross-Language Audit Script for Phase 2 Lifting Certificates (Part 1).
ZERO imports from src/ or theory/. Uses pure Python 3.15 standard library only.
"""

import json
import math
import os
import sys
import time
from collections import Counter, deque

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GROUPS = ["A5", "SL25", "PSL27", "SL27", "A6"]


def odd_part(n: int) -> int:
    if n == 0:
        return 0
    n = abs(n)
    while n % 2 == 0:
        n //= 2
    return n


def mat_mul_int(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0]) if k > 0 else 0
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(n):
                    Ci[j] += a * Bt[j]
    return C


def identity_mat(n):
    I = [[0] * n for _ in range(n)]
    for i in range(n):
        I[i][i] = 1
    return I


def egcd(a: int, b: int):
    """Return (g, x, y) with g >= 0 and a*x + b*y = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def exact_smith_normal_form(rows, num_cols):
    """
    Compute exact integer Smith Normal Form of an m x n matrix over Z,
    tracking unimodular U, U_inv (m x m) and V, V_inv (n x n) and verifying:
      U * M * V == D, U * U_inv == I_m, V * V_inv == I_n,
      D is diagonal with non-negative entries d_0 | d_1 | ... | d_{k-1} > 0.
    Returns list of positive invariant factors [d_0, ..., d_{k-1}].
    """
    m = len(rows)
    n = num_cols
    if m == 0 or n == 0:
        return []

    M_orig = [[int(x) for x in row] for row in rows]
    A = [row[:] for row in M_orig]
    U = identity_mat(m)
    U_inv = identity_mat(m)
    V = identity_mat(n)
    V_inv = identity_mat(n)

    def swap_rows(r1, r2):
        if r1 == r2:
            return
        A[r1], A[r2] = A[r2], A[r1]
        U[r1], U[r2] = U[r2], U[r1]
        for i in range(m):
            U_inv[i][r1], U_inv[i][r2] = U_inv[i][r2], U_inv[i][r1]

    def swap_cols(c1, c2):
        if c1 == c2:
            return
        for i in range(m):
            A[i][c1], A[i][c2] = A[i][c2], A[i][c1]
        for i in range(n):
            V[i][c1], V[i][c2] = V[i][c2], V[i][c1]
        V_inv[c1], V_inv[c2] = V_inv[c2], V_inv[c1]

    def neg_row(r):
        A[r] = [-x for x in A[r]]
        U[r] = [-x for x in U[r]]
        for i in range(m):
            U_inv[i][r] = -U_inv[i][r]

    def add_row(dst, src, k):
        # row[dst] += k * row[src]
        if k == 0:
            return
        for j in range(n):
            A[dst][j] += k * A[src][j]
        for j in range(m):
            U[dst][j] += k * U[src][j]
        # U_inv col[src] -= k * col[dst]
        for i in range(m):
            U_inv[i][src] -= k * U_inv[i][dst]

    def add_col(dst, src, k):
        # col[dst] += k * col[src]
        if k == 0:
            return
        for i in range(m):
            A[i][dst] += k * A[i][src]
        for i in range(n):
            V[i][dst] += k * V[i][src]
        # V_inv row[src] -= k * row[dst]
        for j in range(n):
            V_inv[src][j] -= k * V_inv[dst][j]

    def row_comb(r1, r2, a, b, c, d):
        # [r1'; r2'] = [[a, b], [c, d]] [r1; r2], with det = a*d - b*c = 1
        assert a * d - b * c == 1
        row1, row2 = A[r1][:], A[r2][:]
        A[r1] = [a * row1[j] + b * row2[j] for j in range(n)]
        A[r2] = [c * row1[j] + d * row2[j] for j in range(n)]
        u1, u2 = U[r1][:], U[r2][:]
        U[r1] = [a * u1[j] + b * u2[j] for j in range(m)]
        U[r2] = [c * u1[j] + d * u2[j] for j in range(m)]
        # Inverse matrix is [[d, -b], [-c, a]] acting on columns of U_inv
        for i in range(m):
            x1, x2 = U_inv[i][r1], U_inv[i][r2]
            U_inv[i][r1] = d * x1 - c * x2
            U_inv[i][r2] = -b * x1 + a * x2

    def col_comb(c1, c2, a, b, c, d):
        # [c1', c2'] = [c1, c2] [[a, c], [b, d]], det = a*d - b*c = 1
        assert a * d - b * c == 1
        for i in range(m):
            x1, x2 = A[i][c1], A[i][c2]
            A[i][c1] = a * x1 + b * x2
            A[i][c2] = c * x1 + d * x2
        for i in range(n):
            x1, x2 = V[i][c1], V[i][c2]
            V[i][c1] = a * x1 + b * x2
            V[i][c2] = c * x1 + d * x2
        # V_inv rows: [[d, -c], [-b, a]]
        v1, v2 = V_inv[c1][:], V_inv[c2][:]
        V_inv[c1] = [d * v1[j] - c * v2[j] for j in range(n)]
        V_inv[c2] = [-b * v1[j] + a * v2[j] for j in range(n)]

    k = 0
    limit = min(m, n)
    while k < limit:
        # Find nonzero entry in A[k:, k:] with smallest abs value
        best = None
        for i in range(k, m):
            for j in range(k, n):
                val = abs(A[i][j])
                if val > 0 and (best is None or val < best[0]):
                    best = (val, i, j)
        if best is None:
            break
        _, bi, bj = best
        swap_rows(k, bi)
        swap_cols(k, bj)
        if A[k][k] < 0:
            neg_row(k)

        while True:
            # Clear column k below row k
            for i in range(k + 1, m):
                if A[i][k] != 0:
                    if A[i][k] % A[k][k] == 0:
                        q = A[i][k] // A[k][k]
                        add_row(i, k, -q)
                    else:
                        g, s, t = egcd(A[k][k], A[i][k])
                        # row_comb(k, i, s, t, -A[i][k]//g, A[k][k]//g), det = (s*A[k][k]+t*A[i][k])/g = 1
                        row_comb(k, i, s, t, -(A[i][k] // g), A[k][k] // g)

            # Clear row k right of col k
            changed = False
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    if A[k][j] % A[k][k] == 0:
                        q = A[k][j] // A[k][k]
                        add_col(j, k, -q)
                    else:
                        g, s, t = egcd(A[k][k], A[k][j])
                        col_comb(k, j, s, t, -(A[k][j] // g), A[k][k] // g)
                        changed = True

            if changed:
                continue

            # Check if column k is still zero below row k
            if any(A[i][k] != 0 for i in range(k + 1, m)):
                continue

            # Check divisibility of entire submatrix A[k+1:, k+1:] by A[k][k]
            bad = None
            piv = A[k][k]
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                add_row(k, bad[0], 1)
                continue
            break

        if A[k][k] < 0:
            neg_row(k)
        k += 1

    # Self-verify unimodularity and U * M_orig * V == A
    UM = mat_mul_int(U, M_orig)
    UMV = mat_mul_int(UM, V)
    assert UMV == A, "SNF internal check failed: U*M*V != A"
    assert mat_mul_int(U, U_inv) == identity_mat(m), "U not unimodular"
    assert mat_mul_int(V, V_inv) == identity_mat(n), "V not unimodular"

    # Verify diagonal and divisibility
    inv_factors = []
    for i in range(m):
        for j in range(n):
            if i != j:
                assert A[i][j] == 0, f"Off-diagonal entry nonzero at ({i},{j})"
            elif A[i][i] != 0:
                assert A[i][i] > 0, f"Negative diagonal entry at ({i},{i})"
                inv_factors.append(A[i][i])
    for i in range(len(inv_factors) - 1):
        assert inv_factors[i + 1] % inv_factors[i] == 0, "SNF divisibility failed"
    return inv_factors


def generate_aut_group(n, mul, gens):
    """Independently verify generators are automorphisms and generate full Aut(Q) by BFS."""
    for idx, g in enumerate(gens):
        assert len(g) == n, f"Aut gen {idx} wrong length"
        assert len(set(g)) == n and min(g) == 0 and max(g) == n - 1, f"Aut gen {idx} not bijection"
        assert g[0] == 0, f"Aut gen {idx} does not fix identity 0"
        # Homomorphism check: g(a*b) == g(a)*g(b)
        for a in range(n):
            row_a = a * n
            ga_row = g[a] * n
            for b in range(n):
                if g[mul[row_a + b]] != mul[ga_row + g[b]]:
                    raise AssertionError(f"Aut gen {idx} fails homomorphism at ({a},{b})")

    id_perm = tuple(range(n))
    gens_t = [tuple(g) for g in gens]
    seen = {id_perm}
    q = deque([id_perm])
    while q:
        cur = q.popleft()
        for gen in gens_t:
            nxt = tuple(gen[cur[i]] for i in range(n))
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return list(seen)


def audit_group(gname):
    t0 = time.time()
    cert_path = os.path.join(ROOT, "certificates", f"{gname}.json")
    lift_path = os.path.join(ROOT, "theory", "lifting_certs", f"{gname}_lifting.json")

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    with open(lift_path, "r", encoding="utf-8") as f:
        lift = json.load(f)

    n = cert["invariants"]["order"]
    mul = cert["multiplicationTableFlat"]
    assert len(mul) == n * n, f"{gname}: mul table size mismatch"

    # Verify identity 0 and build inverse array
    for x in range(n):
        assert mul[0 * n + x] == x and mul[x * n + 0] == x, f"{gname}: 0 not identity"
    inv = [-1] * n
    for x in range(n):
        for y in range(n):
            if mul[x * n + y] == 0:
                assert mul[y * n + x] == 0
                assert inv[x] == -1
                inv[x] = y
        assert inv[x] != -1, f"{gname}: element {x} has no inverse"

    # Recompute full Aut(Q)
    aut_gens = cert["autGroup"]["generators"]
    aut_group = generate_aut_group(n, mul, aut_gens)
    assert len(aut_group) == cert["autGroup"]["order"], (
        f"{gname}: |Aut| mismatch: got {len(aut_group)}, cert says {cert['autGroup']['order']}"
    )
    assert lift["summary"]["order"] == n
    assert lift["summary"]["autOrder"] == len(aut_group)

    atomic_pairs = cert["atomicPairs"]
    # Verify atomicPairs structure
    for pid, p in enumerate(atomic_pairs):
        if len(p) == 1:
            assert inv[p[0]] == p[0] and p[0] != 0
        elif len(p) == 2:
            assert inv[p[0]] == p[1] and p[0] != p[1]
        else:
            raise AssertionError(f"{gname}: bad atomic pair {pid}")

    cert_orbits = cert["orbits"]
    lift_orbits = lift["orbits"]
    assert len(cert_orbits) == len(lift_orbits), (
        f"{gname}: orbit count mismatch {len(cert_orbits)} vs {len(lift_orbits)}"
    )

    total_paths = 0
    total_cycles = 0
    snf_hist = Counter()
    obstructed_orbits = []
    winding_odd1_count = 0

    for co, lo in zip(cert_orbits, lift_orbits):
        oid = co["id"]
        assert lo["id"] == oid, f"{gname}: orbit id mismatch"
        assert lo["pairs"] == co["pairs"], f"{gname} orbit {oid}: pairs mismatch"
        assert sorted(lo["elements"]) == sorted(co["elements"]), f"{gname} orbit {oid}: elements mismatch"

        # Reconstruct S from pairs
        S_list = []
        for pid in lo["pairs"]:
            S_list.extend(atomic_pairs[pid])
        S = set(S_list)
        assert len(S) == len(S_list), f"{gname} orbit {oid}: duplicate element in pairs"
        assert sorted(S) == sorted(lo["elements"]), f"{gname} orbit {oid}: S != elements"
        assert 0 not in S
        for s in S:
            assert inv[s] in S, f"{gname} orbit {oid}: S not symmetric"
        assert lo["rank"] == len(lo["pairs"])
        assert lo["degree"] == len(S)

        # Independently verify involutions and nonInvPairs
        invs_in_S = [s for s in S if inv[s] == s]
        non_invs_in_S = [s for s in S if inv[s] != s]
        assert len(invs_in_S) == lo["numInvolutions"], f"{gname} orbit {oid}: numInvolutions mismatch"
        assert len(non_invs_in_S) == 2 * lo["numNonInvPairs"], f"{gname} orbit {oid}: numNonInvPairs mismatch"
        non_inv_pairs = lo["nonInvPairs"]
        assert len(non_inv_pairs) == lo["numNonInvPairs"]
        covered_non_invs = set()
        for a, b in non_inv_pairs:
            assert a in S and b in S and inv[a] == b and a != b
            assert a not in covered_non_invs and b not in covered_non_invs
            covered_non_invs.add(a)
            covered_non_invs.add(b)
        assert covered_non_invs == set(non_invs_in_S), f"{gname} orbit {oid}: nonInvPairs incomplete"

        # Compute Stab_{Aut(Q)}(S)
        stab = [phi for phi in aut_group if all(phi[s] in S for s in S)]
        assert len(stab) == lo["stabSize"] == co["stabSize"], (
            f"{gname} orbit {oid}: stabSize mismatch: calc {len(stab)}, lift {lo['stabSize']}, cert {co['stabSize']}"
        )

        # Partition Q \ {0} into Stab-orbits
        visited_target = [False] * n
        visited_target[0] = True
        stab_orbits = []
        elem_to_orbit_idx = {}
        for x in range(1, n):
            if not visited_target[x]:
                orb = set()
                for phi in stab:
                    y = phi[x]
                    orb.add(y)
                    visited_target[y] = True
                orb_idx = len(stab_orbits)
                stab_orbits.append(orb)
                for y in orb:
                    elem_to_orbit_idx[y] = orb_idx

        assert lo["hamiltonianConnected"] is True, f"{gname} orbit {oid}: not HC!"
        assert lo["failedTargets"] == [], f"{gname} orbit {oid}: non-empty failedTargets"
        assert lo["numTargetOrbits"] == len(stab_orbits), (
            f"{gname} orbit {oid}: numTargetOrbits mismatch: calc {len(stab_orbits)}, lift {lo['numTargetOrbits']}"
        )
        paths = lo["hamiltonianPaths"]
        assert len(paths) == len(stab_orbits), (
            f"{gname} orbit {oid}: path count {len(paths)} != Stab-orbit count {len(stab_orbits)}"
        )

        covered_orb_indices = set()
        for p_entry in paths:
            tgt = p_entry["target"]
            path = p_entry["path"]
            assert 1 <= tgt < n, f"{gname} orbit {oid}: invalid target {tgt}"
            oidx = elem_to_orbit_idx[tgt]
            assert oidx not in covered_orb_indices, (
                f"{gname} orbit {oid}: duplicate target in same Stab-orbit (target={tgt})"
            )
            covered_orb_indices.add(oidx)

            # Verify Hamiltonian path 0 -> tgt
            assert len(path) == n, f"{gname} orbit {oid} tgt {tgt}: bad path length {len(path)}"
            assert path[0] == 0, f"{gname} orbit {oid} tgt {tgt}: does not start at 0"
            assert path[-1] == tgt, f"{gname} orbit {oid} tgt {tgt}: does not end at {tgt}"
            seen_v = [False] * n
            for v in path:
                assert 0 <= v < n and not seen_v[v], f"{gname} orbit {oid} tgt {tgt}: duplicate/invalid vertex"
                seen_v[v] = True
            for i in range(n - 1):
                step = mul[inv[path[i]] * n + path[i + 1]]
                if step not in S:
                    raise AssertionError(
                        f"{gname} orbit {oid} tgt {tgt}: invalid step {path[i]}->{path[i+1]} (step={step})"
                    )
            total_paths += 1

        assert len(covered_orb_indices) == len(stab_orbits), (
            f"{gname} orbit {oid}: missed Stab-orbits!"
        )

        # Verify Winding Cycles and exact SNF
        r = lo["numNonInvPairs"]
        w_cycles = lo["windingCycles"]
        if r == 0:
            assert w_cycles == []
            assert lo["windingSNF"] == []
            assert lo["windingOddPart"] == "1"
            snf_hist["r=0 (pure inv)"] += 1
            winding_odd1_count += 1
        else:
            # Map non-involution elements to (col, sign)
            step_to_w = {}
            for col_idx, (a, b) in enumerate(non_inv_pairs):
                step_to_w[a] = (col_idx, 1)
                step_to_w[b] = (col_idx, -1)

            mat_rows = []
            for cyc_idx, c_entry in enumerate(w_cycles):
                cyc = c_entry["cycle"]
                w_claimed = c_entry["winding"]
                assert len(cyc) == n, f"{gname} orbit {oid} cyc {cyc_idx}: bad length"
                seen_v = [False] * n
                for v in cyc:
                    assert 0 <= v < n and not seen_v[v], f"{gname} orbit {oid} cyc {cyc_idx}: not permutation"
                    seen_v[v] = True
                w_calc = [0] * r
                for i in range(n):
                    u = cyc[i]
                    v = cyc[(i + 1) % n]
                    step = mul[inv[u] * n + v]
                    if step not in S:
                        raise AssertionError(
                            f"{gname} orbit {oid} cyc {cyc_idx}: invalid edge {u}->{v} (step={step})"
                        )
                    if step in step_to_w:
                        col_idx, sgn = step_to_w[step]
                        w_calc[col_idx] += sgn
                assert w_calc == w_claimed, (
                    f"{gname} orbit {oid} cyc {cyc_idx}: winding mismatch: calc {w_calc} vs claimed {w_claimed}"
                )
                mat_rows.append(w_calc)
                total_cycles += 1

            snf = exact_smith_normal_form(mat_rows, r)
            snf_str = [str(x) for x in snf]
            assert snf_str == lo["windingSNF"], (
                f"{gname} orbit {oid}: SNF mismatch: calc {snf_str} vs claimed {lo['windingSNF']}"
            )
            snf_key = "[" + ",".join(snf_str) + "]"
            snf_hist[snf_key] += 1

            if len(snf) < r:
                # Rank deficient
                assert lo["windingOddPart"] in ("0", "INF", "inf", "null", "∞"), (
                    f"{gname} orbit {oid}: rank-deficient oddPart={lo['windingOddPart']}"
                )
                obstructed_orbits.append((oid, r, snf, lo["windingOddPart"]))
            else:
                op = odd_part(snf[-1])
                assert str(op) == lo["windingOddPart"], (
                    f"{gname} orbit {oid}: oddPart mismatch: calc {op} vs claimed {lo['windingOddPart']}"
                )
                if op == 1:
                    winding_odd1_count += 1
                else:
                    obstructed_orbits.append((oid, r, snf, str(op)))

    # Cross-check summary fields
    assert lift["summary"]["totalOrbits"] == len(lift_orbits)
    assert lift["summary"]["totalTargetOrbitsCertified"] == total_paths
    assert lift["summary"]["windingOdd1Orbits"] == winding_odd1_count
    assert lift["summary"]["windingOddGt1Orbits"] == len(obstructed_orbits)
    assert dict(snf_hist) == lift["summary"]["snfHistogram"], (
        f"{gname}: SNF histogram mismatch: calc {dict(snf_hist)} vs summary {lift['summary']['snfHistogram']}"
    )

    elapsed = time.time() - t0
    return {
        "group": gname,
        "order": n,
        "autOrder": len(aut_group),
        "orbits": len(lift_orbits),
        "paths": total_paths,
        "cycles": total_cycles,
        "odd1": winding_odd1_count,
        "obstructed": obstructed_orbits,
        "snfHistogram": dict(snf_hist),
        "elapsed": elapsed,
    }


def main():
    t_all = time.time()
    grand_orbits = 0
    grand_paths = 0
    grand_cycles = 0
    results = []

    for g in GROUPS:
        res = audit_group(g)
        results.append(res)
        grand_orbits += res["orbits"]
        grand_paths += res["paths"]
        grand_cycles += res["cycles"]
        print(
            f"[PASS] {g:5s} | |Q|={res['order']:3d} | |Aut|={res['autOrder']:4d} | "
            f"orbits={res['orbits']:3d} | paths={res['paths']:5d} | cycles={res['cycles']:3d} | "
            f"odd(d_r)=1: {res['odd1']:3d}/{res['orbits']:3d} | obstructed={res['obstructed']} | "
            f"{res['elapsed']:.2f}s"
        )

    print("=" * 95)
    print(
        f"TOTAL VERIFIED: {grand_orbits} orbits, {grand_paths} Hamiltonian paths, "
        f"{grand_cycles} winding cycles in {time.time() - t_all:.2f}s"
    )

    # Check Theorem C subtotal (excluding A5)
    thm_c = [r for r in results if r["group"] != "A5"]
    tc_orbits = sum(r["orbits"] for r in thm_c)
    tc_odd1 = sum(r["odd1"] for r in thm_c)
    tc_paths = sum(r["paths"] for r in thm_c)
    tc_cycles = sum(r["cycles"] for r in thm_c)
    print(
        f"THEOREM C SUBTOTAL (SL25, PSL27, SL27, A6): "
        f"{tc_orbits} orbits, {tc_odd1}/{tc_orbits} odd(d_r)=1, "
        f"{tc_paths} paths, {tc_cycles} winding cycles"
    )

    # Also cross-check master_summary.json
    with open(os.path.join(ROOT, "theory", "lifting_certs", "master_summary.json"), "r", encoding="utf-8") as f:
        ms = json.load(f)
    ms_by_name = {s["groupName"]: s for s in ms["summaries"]}
    for r in results:
        s = ms_by_name[r["group"]]
        assert s["totalOrbits"] == r["orbits"]
        assert s["totalTargetOrbitsCertified"] == r["paths"]
        assert s["windingOdd1Orbits"] == r["odd1"]
        assert s["snfHistogram"] == r["snfHistogram"]
    print("[PASS] master_summary.json 100% consistent with all 5 audited certificates.")


if __name__ == "__main__":
    main()
