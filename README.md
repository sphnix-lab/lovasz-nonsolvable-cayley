# Two Hamiltonian Lifting Theories and Exhaustive Verification for Non-Solvable Cayley Graphs

**Authors:** sphnix-lab and ultraman-xiaoxin  
**Preprint:** [`paper/main.tex`](paper/main.tex) *(compile with `pdflatex paper/main.tex` or Overleaf)*  
**Formal Verification:** Standalone Lean 4.33.1 ([`lean/LovaszLifting.lean`](lean/LovaszLifting.lean), 2,158 lines, 72 proved theorems, zero `sorry`, zero custom axioms)  
**One-Click Verification Suite:** [`audit/run_all_referee_checks.py`](audit/run_all_referee_checks.py)  
**License:** [MIT](LICENSE)

---

## Overview & Main Theorems

Lovász's Conjecture (1969/1970) and the **Cayley Hamiltonian Conjecture** assert that every connected undirected Cayley graph $\mathrm{Cay}(G, S)$ on a finite group $G$ of order $|G| \ge 3$ admits a Hamiltonian cycle. While general theorems cover finite abelian groups (Chen–Quimpo 1981), $p$-groups (Witte 1986), and orders $kp$ with $k < 48$ (Witte Morris–Wilk 2020), the non-solvable regime remained open starting at order $240$ (and order $360$ for simple groups, and order $144$ overall). This repository establishes two complementary infinite-family Hamiltonian lifting theories backed by an exhaustive baseline below order $480$, machine-verifiable certificates, and formal verification in Lean 4:

1. **Main Theorem I — Non-Normal Borel Coset Lifting on $\mathrm{PSL}(2, q)$ ([`paper/main.tex`](paper/main.tex) §4, [`docs/borel_prime_path_constructions.md`](docs/borel_prime_path_constructions.md)):**
   - **Weakened Torus-Coset Reachability & Bridge Parity Cocycle Law (Theorems 4.3–4.4):** For every prime power $q \ge 7$ and every symmetric generating set $S$ of $\mathrm{PSL}(2, q)$ whose Borel intersection $S_B = S \cap B_q$ generates $B_q$, $\mathrm{Cay}(\mathrm{PSL}(2, q), S)$ admits an explicit deterministic **1-pass Borel coset-lifted Hamiltonian cycle** whenever every conjugate torus coset $O = b T'$ contains $\ge \lfloor k/2 \rfloor + 1$ reachable endpoints (or $\ge \lfloor k/4 \rfloor + 1$ odd-sign endpoints when $q \equiv 1 \pmod 4$ and $\mathrm{Cay}(B_q, S_B)$ is bipartite). We prove that $B_q$ admits bipartite connected Cayley graphs *if and only if* $q \equiv 1 \pmod 4$, derive the exact closed-form **Bridge Parity Cocycle Law**
     $$\varepsilon_w(C_z \to C_{z'}) = \eta(\gamma)\,\eta(r(z, z')),$$
     and construct a universally parity-compatible $\mathbb{F}_p$-basis boustrophedon ordering for every $q = p^f \equiv 1 \pmod 4$ and every bridge $w \notin B_q$.
   - **Unconditional Elimination of the Borel Fiber Hypothesis (Theorems 4.9–4.10):** We unconditionally remove the fiber hypothesis for **(i) all primes $p \ge 7$** whenever $S \cap U_p \neq \emptyset$ (via the Two-Column 8-Shift Lemma, Universal Zipper Return Lemma, and Cauchy–Davenport/Chen–Quimpo), and **(ii) all prime powers $q = p^f \ge 7$** whenever $\langle S \cap U_q \rangle = U_q$ (via Chen–Quimpo, inductive column-splicing, and distinctness of twisted $\mathbb{F}_2$-linear functionals for $q = 2^f \ge 8$).
   - **Exhaustive & Targeted Verification:** Exhaustive verification across **9 Borel groups** ($B_7, B_8, B_9, B_{11}, B_{13}, B_{16}, B_{17}, B_{19}, B_{25}$, up to order 300) confirms **62/62 (100%)** full HC/HL across **22,940 MSGS** (**6,909** verified paths, **2,299** deterministic constructor paths, **0 exceptions**), alongside **1,699,392** exact cocycle checks and targeted verification of **44/44** instances up to $|\mathrm{PSL}(2, 16)| = 4{,}080$.

2. **Main Theorem II — Unconditional Direct-Product Lifting for All Five Smallest Perfect Groups $Q \times \mathbb{Z}_{p^k}$ ([`paper/main.tex`](paper/main.tex) §5, [`docs/a5_multicycle_voltage_splicing.md`](docs/a5_multicycle_voltage_splicing.md)):**
   - **Unconditional Prime-Power Theorem (Theorem 5.1):** For **all five smallest finite perfect groups**
     $$Q \in \bigl\{\, A_5,\; \mathrm{SL}(2, 5),\; \PSL(2, 7),\; \mathrm{SL}(2, 7),\; A_6 \,\bigr\}$$
     and **every odd prime power $p^k$ ($p \ge 3$ prime, $k \ge 1$, zero congruence restrictions on $p$)**, **every** connected undirected Cayley graph on $Q \times \mathbb{Z}_{p^k}$ has a Hamiltonian cycle—removing the $p \equiv 1 \pmod{30}$ congruence hypothesis of Witte Morris (2016) on $A_5 \times \mathbb{Z}_p$ and extending unconditionally to five base groups and arbitrary odd prime powers.
   - **Maschke–Planar Stokes Duality & Zero-Voltage $2$-Factor Merging (Theorem 5.2 & Lemmas 2.8–2.9):** Across all **419** $\mathrm{Aut}(Q)$-orbits (**162,167 MSGS**, **66,532** certified Hamiltonian paths, **1,236** winding cycles), **415/419** orbits (including 100% of all 399 orbits of $\mathrm{SL}(2,5), \mathrm{PSL}(2,7), \mathrm{SL}(2,7), A_6$) have single-cycle winding-lattice Smith Normal Form odd part equal to $1$. By Maschke's classification (1896) and discrete Stokes' Theorem on $S^2$, we explain the unique 4 obstructed orbits on $A_5$ (including $w \equiv 0$ on Orbit #12, $w \in \{-29,0,+29\}$ on Orbit #11, and $4w_1 + w_2 = 29(P-6)$ on Orbit #17) and resolve all 4 unconditionally via **6 symbolic $\mathbb{Z}[\vec{\alpha}, \beta]$-exact Zero-Voltage $2$-Factor Merge certificates** (`theory/a5_splice_certs.json`, including a 60-sheet mod-3 merge covering $A_5 \times \mathbb{Z}_{3^k}$ for all $k \ge 1$), materialized and verified up to $|A_5 \times \mathbb{Z}_{841}| = 50{,}460$.

3. **Main Theorem III — Exhaustive Computational Baseline Below Order $480$ and at Order $144$:**
   - All **25** finite non-solvable groups of order $|G| < 480$ (resolving all non-abelian simple groups of order $\le 500$: $A_5, \mathrm{PSL}(2,7), A_6$) plus **5** open-frontier groups of order $144$ are exhaustively verified (**30 groups, 10,113 orbits, 1,973,115 MSGS, 0 counterexamples**), certified 100% complete by zero-symmetry-breaking MRV enumeration and the Pigeonhole Principle.

---

## 1. Exhaustive Baseline Tables (30 Groups, 10,113 Orbits, 1,973,115 MSGS)

### Table 1: Open Frontier A — All 8 Non-Solvable Groups of Order 240

| Group | $\|G\|$ | $\|Z\|$ | $\|G'\|$ | $\|\Phi\|$ | $\|\mathrm{Aut}\|$ | $\|\mathcal{M}(G)\|$ | Pairs | Method | $\mathrm{Aut}$-Orbits | Total MSGS | Deg (Min–Max) | Max Rank | All Ham? | Time (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|:---:|---:|:---:|---:|
| `A5_x_C4` | 240 | 4 | 60 | 2 | 240 | 22 | 135 | Frattini-lifted | 393 | 37,720 | 3–8 | 4 | **YES (393/393)** | 143 |
| `A5_x_C2xC2` | 240 | 4 | 60 | 1 | 720 | 24 | 151 | Direct | 354 | 151,020 | 3–8 | 5 | **YES (354/354)** | 194 |
| `SL25_x_C2` | 240 | 4 | 120 | 2 | 240 | 22 | 121 | Frattini-lifted | 228 | 22,560 | 4–7 | 4 | **YES (228/228)** | 107 |
| `SL25_circ_C4` | 240 | 4 | 120 | 2 | 240 | 22 | 135 | Frattini-lifted | 284 | 38,740 | 3–8 | 4 | **YES (284/284)** | 103 |
| `S5_x_C2` | 240 | 2 | 60 | 1 | 240 | 24 | 145 | Direct | 687 | 111,890 | 3–8 | 5 | **YES (687/687)** | 191 |
| `A5_rtimes_C4` | 240 | 2 | 60 | 2 | 240 | 22 | 135 | Frattini-lifted | 276 | 34,205 | 3–8 | 4 | **YES (276/276)** | 111 |
| `2S5_plus` | 240 | 2 | 120 | 2 | 240 | 22 | 130 | Frattini-lifted | 201 | 30,340 | 3–7 | 4 | **YES (201/201)** | 80 |
| `2S5_minus` | 240 | 2 | 120 | 2 | 240 | 22 | 120 | Frattini-lifted | 171 | 19,565 | 4–8 | 4 | **YES (171/171)** | 79 |
| **Subtotal (Order 240)** | | | | | | | | | **2,594** | **446,040** | | | **100% PASS** | **1,008** |

### Table 2: Open Frontier C — All 11 Higher-Order Non-Solvable Groups (Orders 300, 336, 360, 420)

| Group | $\|G\|$ | $\|Z\|$ | $\|G'\|$ | $\|\Phi\|$ | $\|\mathrm{Aut}\|$ | $\|\mathcal{M}(G)\|$ | Pairs | Method | $\mathrm{Aut}$-Orbits | Total MSGS | Deg (Min–Max) | Max Rank | All Ham? | Time (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|:---:|---:|:---:|---:|
| `A5_x_C5` | 300 | 5 | 60 | 1 | 480 | 22 | 157 | Direct | 203 | 41,300 | 3–8 | 4 | **YES (203/203)** | 163 |
| `PSL27_x_C2` | 336 | 2 | 168 | 1 | 336 | 23 | 189 | Direct | 372 | 82,082 | 3–7 | 5 | **YES (372/372)** | 160 |
| `SL27` | 336 | 2 | 336 | 2 | 336 | 22 | 168 | Frattini-lifted | 150 | 27,468 | 4–8 | 4 | **YES (150/150)** | 67 |
| `PGL27` | 336 | 1 | 168 | 1 | 336 | 58 | 192 | Direct | 252 | 55,398 | 3–6 | 3 | **YES (252/252)** | 81 |
| `A6` *(simple)* | 360 | 1 | 360 | 1 | 1440 | 52 | 202 | Direct | 156 | 123,510 | 3–8 | 4 | **YES (156/156)** | 193 |
| `A5_x_C6` | 360 | 6 | 60 | 1 | 240 | 23 | 195 | Direct | 1,334 | 147,900 | 3–9 | 5 | **YES (1334/1334)** | 498 |
| `SL25_x_C3` | 360 | 6 | 120 | 2 | 240 | 22 | 180 | Frattini-lifted | 460 | 57,520 | 4–8 | 4 | **YES (460/460)** | 182 |
| `A5_x_S3` | 360 | 1 | 180 | 1 | 720 | 25 | 211 | Direct | 980 | 363,630 | 3–9 | 5 | **YES (980/980)** | 379 |
| `S5_x_C3` | 360 | 3 | 60 | 1 | 240 | 23 | 192 | Direct | 945 | 123,020 | 3–9 | 5 | **YES (945/945)** | 331 |
| `C3_rtimes_S5` | 360 | 1 | 180 | 1 | 720 | 25 | 202 | Direct | 713 | 274,485 | 3–9 | 5 | **YES (713/713)** | 363 |
| `A5_x_C7` | 420 | 7 | 60 | 1 | 720 | 22 | 217 | Direct | 282 | 93,240 | 3–8 | 4 | **YES (282/282)** | 177 |
| **Subtotal (300–420)** | | | | | | | | | **5,847** | **1,389,553** | | | **100% PASS** | **2,594** |

### Table 3: Open Frontier B — Five Non-Abelian, Non-Metacyclic, Non-$p$-Groups of Order 144

| Group | $\|G\|$ | $\|Z\|$ | $\|G'\|$ | $\|\Phi\|$ | $\|\mathrm{Aut}\|$ | $\|\mathcal{M}(G)\|$ | Pairs | Method | $\mathrm{Aut}$-Orbits | Total MSGS | Deg (Min–Max) | Max Rank | All Ham? | Time (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|:---:|---:|:---:|---:|
| `A4_x_A4` | 144 | 1 | 16 | 1 | 1152 | 12 | 79 | Direct | 34 | 13,572 | 4–8 | 4 | **YES (34/34)** | 129 |
| `S4_x_S3` | 144 | 1 | 36 | 1 | 144 | 13 | 91 | Direct | 826 | 60,444 | 3–8 | 5 | **YES (826/826)** | 129 |
| `SL23_x_S3` | 144 | 2 | 24 | 2 | 288 | 9 | 75 | Frattini-lifted | 95 | 8,856 | 4–7 | 4 | **YES (95/95)** | 48 |
| `AGammaL1_9` | 144 | 1 | 36 | 1 | 144 | 12 | 82 | Direct | 42 | 4,896 | 3–6 | 3 | **YES (42/42)** | 14 |
| `GL23_x_C3` | 144 | 6 | 24 | 2 | 96 | 9 | 78 | Frattini-lifted | 209 | 9,840 | 3–7 | 4 | **YES (209/209)** | 43 |
| **Subtotal (Order 144)** | | | | | | | | | **1,206** | **97,608** | | | **100% PASS** | **363** |

### Table 4: Validation Baseline — Non-Solvable Groups of Orders 60, 120, 168, 180

| Group | $\|G\|$ | $\|Z\|$ | $\|G'\|$ | $\|\Phi\|$ | $\|\mathrm{Aut}\|$ | $\|\mathcal{M}(G)\|$ | Pairs | Method | $\mathrm{Aut}$-Orbits | Total MSGS | Deg (Min–Max) | Max Rank | All Ham? | Time (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|:---:|---:|:---:|---:|
| `A5` | 60 | 1 | 60 | 1 | 120 | 21 | 37 | Direct | 20 | 1,095 | 3–6 | 3 | **YES (20/20)** | 32 |
| `A5_x_C2` | 120 | 2 | 60 | 1 | 120 | 22 | 75 | Direct | 127 | 9,195 | 3–7 | 4 | **YES (127/127)** | 83 |
| `S5` | 120 | 1 | 60 | 1 | 120 | 22 | 72 | Direct | 91 | 6,830 | 3–7 | 4 | **YES (91/91)** | 61 |
| `SL25` | 120 | 2 | 120 | 2 | 120 | 21 | 60 | Frattini-lifted | 45 | 2,380 | 4–6 | 3 | **YES (45/45)** | 35 |
| `PSL27` | 168 | 1 | 168 | 1 | 336 | 22 | 94 | Direct | 48 | 7,714 | 3–6 | 4 | **YES (48/48)** | 68 |
| `A5_x_C3` | 180 | 3 | 60 | 1 | 240 | 22 | 97 | Direct | 135 | 12,700 | 3–8 | 4 | **YES (135/135)** | 72 |
| **Subtotal (Baseline)** | | | | | | | | | **466** | **39,914** | | | **100% PASS** | **351** |

---

## 2. Infinite-Family Lifting Certificate Summaries

### 2.1 Direct-Product Lifting ($Q \times \mathbb{Z}_{p^k}$, All Odd Prime Powers $p^k$)

| Perfect Group $Q$ | Order | $|\mathrm{Aut}(Q)|$ | Orbits | Total MSGS | Ham-Connected Paths | Winding Cycles | $\mathrm{odd}(d_r) = 1$ | Multi-Cycle Merge Certs | Coverage |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: | :---: |
| **$A_5 \cong \mathrm{PSL}(2, 5)$** | 60 | 120 | **20** | 1,095 | 577 (20/20) | 32 | 16 / 20 | **6 certs (4/4 Stokes)** | **100% all odd $p^k$** |
| $\mathrm{SL}(2, 5)$ | 120 | 120 | **45** | 2,380 | 2,455 (45/45) | 157 | 45 / 45 | — | **100% all odd $p^k$** |
| $\mathrm{PSL}(2, 7)$ | 168 | 336 | **48** | 7,714 | 3,969 (48/48) | 118 | 48 / 48 | — | **100% all odd $p^k$** |
| $\mathrm{SL}(2, 7)$ | 336 | 336 | **150** | 27,468 | 27,767 (150/150) | 539 | 150 / 150 | — | **100% all odd $p^k$** |
| $A_6 \cong \mathrm{PSL}(2, 9)$ | 360 | 1,440 | **156** | 123,510 | 31,764 (156/156) | 390 | 156 / 156 | — | **100% all odd $p^k$** |
| **Grand Total** | | | **419** | **162,167** | **66,532 (100%)** | **1,236** | **415 / 419** | **+4/4 = 419/419** | **100% UNCONDITIONAL** |

### 2.2 Exhaustive Borel Fiber Verification Across 9 Groups ($B_7$ through $B_{25}$)

| Borel Group | $q = p^f$ | Order | $k$ | $|\mathrm{Aut}(B_q)|$ | Orbits | Total MSGS | Case I / IIa / IIb | Non-Bip HC | Bipartite HL | Verified Paths |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: | :---: | ---: |
| $B_7$ | $7^1$ | 21 | 3 | 42 | 2 | 42 | 1 / 1 / 0 | **2 / 2** | 0 / 0 | 22 |
| $B_{11}$ | $11^1$ | 55 | 5 | 110 | 5 | 330 | 2 / 2 / 1 | **5 / 5** | 0 / 0 | 170 |
| $B_{13}$ | $13^1$ | 78 | 6 | 156 | 6 | 702 | 2 / 1 / 3 | **4 / 4** | **2 / 2** | 296 |
| $B_{17}$ | $17^1$ | 136 | 8 | 272 | 9 | 1,904 | 2 / 2 / 5 | **6 / 6** | **3 / 3** | 822 |
| $B_{19}$ | $19^1$ | 171 | 9 | 342 | 12 | 3,078 | 3 / 3 / 6 | **12 / 12** | 0 / 0 | 1,554 |
| $B_8$ | $2^3$ | 56 | 7 | 168 | 3 | 420 | 1 / 1 / 1 | **3 / 3** | 0 / 0 | 141 |
| $B_9$ | $3^2$ | 36 | 4 | 144 | 3 | 144 | 1 / 1 / 1 | **2 / 2** | **1 / 1** | 37 |
| $B_{16}$ | $2^4$ | 240 | 15 | 960 | 9 | 6,720 | 2 / 1 / 6 | **9 / 9** | 0 / 0 | 1,697 |
| $B_{25}$ | $5^2$ | 300 | 12 | 1,200 | 13 | 9,600 | 3 / 1 / 9 | **10 / 10** | **3 / 3** | 2,170 |
| **Total (9 Groups)** | | | | | **62** | **22,940** | **17 / 13 / 32** | **53 / 53 (100%)** | **9 / 9 (100%)** | **6,909 (0 fail)** |

---

## 3. Standalone Lean 4.33.1 Formalization (`lean/LovaszLifting.lean`)

**2,158 lines, 72 proved theorems (15 flagship results), core `Init` only (zero Mathlib imports, zero `sorry`, zero custom `axiom`):**

- **Reduction & Orbit Invariance:** `theorem1a_spanning_subgraph_mono`, `theorem1b_aut_invariant`
- **Cyclic Voltage & $2$-Factor Lifting:** `theorem2_factor_group_voltage_lift`, `lemma2_7_two_factor_splice`, `theorem4a_zero_voltage_closure`, `theorem4b_var_cycle_concat`, `lemma4c_circle_two_cut_order`
- **Winding-Lattice SNF & Case Completeness:** `theorem5_1_snf_full_rank_mod_p`, `theorem5_1_cases_complete`
- **Non-Normal Coset Lifting & Bridge Parity Cocycle:** `theorem3_coset_lifting_concat`, `lemma3a_bridge_avoidance`, `lemma3b_bipartite_parity_closure`, `theorem4_3a_bridge_cocycle_identity`, `theorem4_3b_boustrophedon_cocycle_trivial`, `theorem4_3c_bipartite_boustrophedon_closure`

---

## 4. Quick Reproduction

```bash
# Run the complete independent verification suite (enum boundary, 30 baseline certs,
# 5 perfect-group lifting certs, A5 multi-cycle splice certs, 9 Borel groups + cocycle/Stokes, Lean 4):
python audit/run_all_referee_checks.py

# Verify all 30 README baseline table rows against JSON certificates:
python audit/verify_readme_tables.py

# Typecheck the standalone Lean 4.33.1 formalization directly:
lean lean/LovaszLifting.lean

# Compile the LaTeX manuscript (e.g., locally via TeX Live or on Overleaf):
pdflatex paper/main.tex
```

---

## 5. Repository Structure

- `paper/main.tex` — Complete LaTeX manuscript (*Two Hamiltonian Lifting Theories for Non-Solvable Cayley Graphs*).
- `docs/` — Detailed standalone proofs for $A_5 \times \mathbb{Z}_{p^k}$ multi-cycle voltage splicing (`a5_multicycle_voltage_splicing.md`) and $\mathrm{PSL}(2, q)$ Borel fiber constructions (`borel_prime_path_constructions.md`).
- `lean/LovaszLifting.lean` — Standalone Lean 4.33.1 formalization (72 proved theorems, 0 `sorry`, 0 external dependencies).
- `src/` — Group-theory engine, automorphism group computation, maximal-subgroup hitting-set & Frattini enumerators, Hamiltonian cycle finder, and verification scripts.
- `certificates/` — All 30 self-contained JSON baseline certificates (10,113 orbits, 1,973,115 MSGS).
- `theory/` — Coset-structure analysis, Bridge Parity Cocycle & Borel fiber verifiers, large-order $\mathrm{PSL}(2, q)$ verification up to order 4,080, $A_5$ multi-cycle voltage splicing certificates (`a5_splice_certs.json`), and perfect-group HC/SNF lifting certificates (`lifting_certs/`).
- `audit/` — Zero-shared-code independent verification scripts and single-entry verifier (`run_all_referee_checks.py`).
