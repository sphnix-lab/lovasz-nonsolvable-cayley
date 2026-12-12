# Unconditional Proof of Lovász's Conjecture for $A_5 \times \mathbb{Z}_{p^k}$ ($p \ge 3$ Prime, $k \ge 1$) via Zero-Voltage $2$-Factor Merging

**Certificate & Verification Engine:** [`theory/a5_multicycle_splice.js`](../theory/a5_multicycle_splice.js)  
**Machine-Verifiable Certificates:** [`theory/a5_splice_certs.json`](../theory/a5_splice_certs.json)  
**Base Lifting Certificates:** [`theory/lifting_certs/A5_lifting.json`](../theory/lifting_certs/A5_lifting.json)  
**Status:** **100% UNCONDITIONAL PROOF COMPLETED** — All 4 Maschke–Stokes single-cycle-obstructed $\mathrm{Aut}(A_5)$-orbits (#12, #11, #10, #17) resolved for **every odd prime power $p^k$ ($p \ge 3$ prime, $k \ge 1$)**, including all non-zero involution lifts $\beta \in p\mathbb{Z}_{p^k}$, with **6/6** symbolic $\mathbb{Z}[\vec{\alpha}, \beta]$-exact certificates and **23/23** deterministic end-to-end concrete verifications up to order **50,460** ($A_5 \times \mathbb{Z}_{841}$).

---

## 1. Main Theorem — Complete Resolution of $A_5 \times \mathbb{Z}_{p^k}$

### Theorem 1.1 (Unconditional Hamiltonicity of $A_5 \times \mathbb{Z}_{p^k}$)
*For **every odd prime power $p^k$** ($p \ge 3$ prime, $k \ge 1$, with zero congruence restrictions on $p$ — including $p = 3, 5, 19, 29$) and **every** symmetric generating set $S = S^{-1} \subseteq (A_5 \times \mathbb{Z}_{p^k}) \setminus \{(1, 0)\}$, the undirected Cayley graph $\mathrm{Cay}(A_5 \times \mathbb{Z}_{p^k}, S)$ has a Hamiltonian cycle.*

*(Historical comparison: Witte Morris (2016) established Hamiltonicity of all Cayley graphs on $A_5 \times \mathbb{Z}_p$ for primes $p \equiv 1 \pmod{30}$ using group-theoretic factorizations. Theorem 1.1 removes all congruence conditions on $p$ and extends unconditionally to every odd prime power $p^k$ for all $k \ge 1$.)*

### Reduction to the 4 Obstructed Orbits in Case 3
By the four-case framework of Theorem 5.1 (`paper/main.tex`, Section 5) and the complete machine-verified certificates in `theory/lifting_certs/A5_lifting.json` (all **20/20** $\mathrm{Aut}(A_5)$-orbits of MSGS of $A_5$ are certified **Hamiltonian-connected** via 577 explicit $\mathrm{Stab}$-orbit Hamiltonian paths):
- **Cases 1, 2a, and 2b** (unit fiber generator, redundant unit generator outside $\bar{S}_0$, or non-injective lift mod $p$ on $\bar{S}_0$) are already resolved unconditionally for **all 20/20 orbits of $A_5$** and all odd prime powers $p^k$ via Lemmas 1.3 and 1.4.
- **Case 3** (injective lift mod $p$ on $\bar{S}_0$ with non-zero unit weight): Choosing one symmetric representative lift $(s_i, \pm \alpha_i) \in S$ for each non-involution atomic pair $\{s_i, s_i^{-1}\} \subseteq \bar{S}_0$ ($1 \le i \le r$) and one symmetric lift pair $(t_a, \pm \beta_a) \in S$ for each involution $t_a \in \bar{S}_0$ ($1 \le a \le t$), we obtain a symmetric subset $S_0 \subseteq S$ satisfying:
  1. $\vec{\alpha} = (\alpha_1, \dots, \alpha_r) \in \mathbb{Z}_{p^k}^r$ has $\vec{\alpha} \not\equiv \vec{0} \pmod p$ (so $r \ge 1$), and
  2. Every involution lift satisfies $2\beta_a \equiv 0 \pmod p \implies p \mid \beta_a$ (since $p$ is odd; possibly $\beta_a = 0$, in which case $(t_a, 0)$ is a single involution).

  By Lemma 1.1 (spanning subgraph monotonicity), any Hamiltonian cycle in $\mathrm{Cay}(A_5 \times \mathbb{Z}_{p^k}, S_0)$ is a Hamiltonian cycle in $\mathrm{Cay}(A_5 \times \mathbb{Z}_{p^k}, S)$.

  Across all 20 $\mathrm{Aut}(A_5)$-orbits, **16/20** already satisfy $\mathrm{odd}(d_r(\bar{S}_0)) = 1$ (resolved for all odd $p^k$ by single-cycle lifting, Lemma 1.3). **Exactly 4 orbits** remain obstructed in Case 3 under single-cycle lifting:
  1. **Orbit #12** (`[1, 3, 9]`, $|a|=3, |t|=2, |at|=5$, Truncated Dodecahedron, SNF `[]`): $w(\bar{C}) = 0$ identically; obstructed for **all** odd primes $p \ge 3$.
  2. **Orbit #11** (`[6, 9, 13]`, $|a|=5, |t|=2, |at|=3$, Truncated Icosahedron, SNF `[29]`): $w(\bar{C}) \in \{-29, 0, +29\}$; obstructed **only at $p = 29$**.
  3. **Orbit #10** (`[2, 9, 25]`, $|a|=5, |t|=2, |at|=5$, Genus-4 $(2,5,5)$, SNF `[19]`): certified winding $19$; obstructed **only at $p = 19$**.
  4. **Orbit #17** (`[2, 8, 25, 41]`, $|a|=5, |b|=3, |ab^{-1}|=2$, Planar $(3,5,2)$, $r = 2$, no involutions, SNF `[1, 58]`): $4 w_1(\bar{C}) + w_2(\bar{C}) \equiv 0 \pmod{29}$; obstructed **only at $p = 29$ along the 1D kernel direction $\vec{\alpha} \propto (4, 1) \pmod{29}$**.

---

## 2. The Core Lifting Mechanism: Zero-Voltage Max-2-Per-Cycle $2$-Factor Merge Lemmas

We introduce a completely self-contained, elementary, and Lean-4-formalizable multi-cycle lifting mechanism that bypasses every single-cycle Stokes–Euler obstruction.

### Lemma P1.1 (Zero-Voltage Max-2-Per-Cycle $2$-Factor Merge Lemma)
*Let $Q$ be a finite group of order $q$, let $p^k$ be an odd prime power ($p \ge 3, k \ge 1$), and let $S_0 \subseteq (Q \times \mathbb{Z}_{p^k}) \setminus \{(1,0)\}$ be a Case-3 symmetric lift of an MSGS $\bar{S}_0$ of $Q$ with non-involution lifts $(s_i, \pm\alpha_i)$ ($\vec{\alpha} \not\equiv \vec{0} \pmod p$) and involution lifts $(t_a, \pm\beta_a)$ ($p \mid \beta_a$). Assign formal linear weights $\mathrm{wt}(x \to y) \in \mathbb{Z}[\vec{\alpha}, \vec{\beta}]$ to directed edges of $\mathrm{Cay}(Q, \bar{S}_0)$ ($\pm \alpha_i$ for $s_i^{\pm 1}$; a chosen sign $\pm\beta_a$ for $t_a$, reversed on $y \to x$).*

*Suppose $\mathrm{Cay}(Q, \bar{S}_0)$ admits a spanning $2$-factor $\mathcal{F} = \{D_1, \dots, D_s\}$ ($s \ge 2$, each $|D_j| \ge 3$) together with a single simple alternating cycle*
$$K = (e_0, f_0, e_1, f_1, \dots, e_{R-1}, f_{R-1}), \qquad e_i = (u_i \to v_i) \in E(\mathcal{F}), \quad f_i = (u_i \to v_{(i+1)\bmod R}) \in E(\mathrm{Cay}(Q, \bar{S}_0)) \setminus E(\mathcal{F}),$$
*such that:*
1. *(Single-Cycle Lifting of Each Component)* For every $j \in \{1, \dots, s\}$, the non-involution winding vector $w(D_j) \in \mathbb{Z}^r$ satisfies
   $$w(D_j) \cdot \vec{\alpha} \not\equiv 0 \pmod p.$$
2. *(Exact Zero-Voltage Identity in $\mathbb{Z}[\vec{\alpha}, \vec{\beta}]$)* Assigning a fixed lift sign $\varepsilon_{\mathrm{cyc}}(e) \in \{+1, -1\}$ to every involution edge $e$ of $\mathcal{F}$ (determining $\mathrm{wt}(e_i)$ consistently with its orientation in $D_{c_i}$) and a sign $\varepsilon(f_i) \in \{+1, -1\}$ to every involution bridge $f_i$, the alternating voltage sum vanishes identically in $\mathbb{Z}[\vec{\alpha}, \vec{\beta}]$:
   $$\sum_{i=0}^{R-1} \bigl(\mathrm{wt}(f_i) - \mathrm{wt}(e_i)\bigr) = 0 \in \mathbb{Z}[\vec{\alpha}, \vec{\beta}].$$
3. *(Max-2-Per-Cycle Vertex-Disjointness & Base Connectivity)* Each cycle $D_j$ contains $m_j \in \{1, 2\}$ edges of $\{e_0, \dots, e_{R-1}\}$, and the base symmetric difference $\Gamma := \mathcal{F} \triangle K$ is a single Hamiltonian cycle of $\mathrm{Cay}(Q, \bar{S}_0)$.

*Then $\mathrm{Cay}(Q \times \mathbb{Z}_{p^k}, S_0)$ admits an explicit, deterministic Hamiltonian cycle of length $q \cdot p^k$ — for **all** $k \ge 1$ and **all** involution lifts $\beta_a \in p\mathbb{Z}_{p^k}$.*

#### Proof of Lemma P1.1
1. **Involution-Lift Invariance of Component Lifting ($k \ge 1$):** For each cycle $D_j = (q_{j,0}, \dots, q_{j, L_j - 1})$ of $\mathcal{F}$, lift each directed step $(q_{j,\ell} \to q_{j,\ell+1})$ across all $z \in \mathbb{Z}_{p^k}$ using its chosen weight (with sign $\varepsilon_{\mathrm{cyc}}$ on involution edges). The net lifted voltage of $D_j$ in $\mathbb{Z}_{p^k}$ is
   $$v(D_j) = w(D_j)\cdot\vec{\alpha} + \sum_{a=1}^{t} b_a(D_j)\,\beta_a \pmod{p^k}.$$
   Since $p \mid \beta_a$ for every $a$, we have $v(D_j) \equiv w(D_j) \cdot \vec{\alpha} \not\equiv 0 \pmod p$, hence $\gcd(v(D_j), p^k) = 1$ for **all** $k \ge 1$ and **all** $\beta_a \in p\mathbb{Z}_{p^k}$. By Lemma 1.3 applied to the subgraph $V(D_j) \times \mathbb{Z}_{p^k}$, the lifted component $\widetilde{D}_j$ is **one single simple cycle** of length $L_j \cdot p^k$. Thus $\widetilde{\mathcal{F}} = \{\widetilde{D}_1, \dots, \widetilde{D}_s\}$ is a spanning $2$-factor of $\mathrm{Cay}(Q \times \mathbb{Z}_{p^k}, S_0)$.

2. **Exact Height Closure of the Lifted Alternating Cycle $\widetilde{K}$:** Define lifted heights recursively starting at $z(v_0) := 0 \in \mathbb{Z}_{p^k}$:
   $$z(u_i) := z(v_i) - \mathrm{wt}(e_i) \pmod{p^k}, \qquad z(v_{i+1}) := z(u_i) + \mathrm{wt}(f_i) \pmod{p^k} \qquad (i = 0, \dots, R-1),$$
   where $\mathrm{wt}(\cdot)$ is evaluated at the concrete $(\vec{\alpha}, \vec{\beta}) \in \mathbb{Z}_{p^k}^{r+t}$. By Condition (2),
   $$z(v_R) = z(v_0) + \sum_{i=0}^{R-1}\bigl(\mathrm{wt}(f_i) - \mathrm{wt}(e_i)\bigr) \equiv 0 = z(v_0) \pmod{p^k}.$$
   For each $i$, the lifted edge $\widetilde{e}_i = \{(u_i, z(u_i)), (v_i, z(v_i))\}$ satisfies $z(v_i) = z(u_i) + \mathrm{wt}(e_i)$, so $\widetilde{e}_i$ is an actual edge of $\widetilde{D}_{c_i} \subset \widetilde{\mathcal{F}}$. Likewise, $\widetilde{f}_i = \{(u_i, z(u_i)), (v_{i+1}, z(v_{i+1}))\}$ satisfies $z(v_{i+1}) = z(u_i) + \mathrm{wt}(f_i)$, so $\widetilde{f}_i$ is an actual edge of $\mathrm{Cay}(Q \times \mathbb{Z}_{p^k}, S_0) \setminus E(\widetilde{\mathcal{F}})$ (since $\{u_i, v_{i+1}\} \notin E(\mathcal{F})$). Because $K$ is a simple cycle in $Q$, all $2R$ base vertices $u_0, v_0, \dots, u_{R-1}, v_{R-1}$ are pairwise distinct in $Q$; hence all $2R$ lifted endpoints $(u_i, z(u_i)), (v_i, z(v_i))$ are pairwise distinct in $Q \times \mathbb{Z}_{p^k}$, all deleted edges $\widetilde{e}_i$ are pairwise vertex-disjoint, and all added edges $\widetilde{f}_i$ are pairwise vertex-disjoint. Therefore $\widetilde{\Gamma} := \widetilde{\mathcal{F}} \triangle \widetilde{K}$ is a spanning $2$-regular subgraph of $\mathrm{Cay}(Q \times \mathbb{Z}_{p^k}, S_0)$.

3. **Circle $2$-Cut Topological Invariance ($m_j \in \{1, 2\}$):** Orient each base cycle $D_j$ arbitrarily; this lifts to a consistent orientation of the single cycle $\widetilde{D}_j$.
   - **Case $m_j = 1$:** Let $e_a = (x_a \to y_a)$ be the unique deleted edge of $D_j$ (oriented along $D_j$). Deleting $e_a$ from $D_j$ leaves a single path pairing $y_a \leftrightarrow x_a$. Deleting $\widetilde{e}_a$ from $\widetilde{D}_j$ likewise leaves a single path covering $V(D_j) \times \mathbb{Z}_{p^k}$ and pairing $(y_a, z(y_a)) \leftrightarrow (x_a, z(x_a))$.
   - **Case $m_j = 2$:** Let $e_a = (x_a \to y_a)$ and $e_b = (x_b \to y_b)$ be the two deleted edges of $D_j$, both oriented in the forward direction of $D_j$. Because $K$ is simple in $Q$, $\{x_a, y_a\} \cap \{x_b, y_b\} = \emptyset$, so $\widetilde{e}_a$ and $\widetilde{e}_b$ are two vertex-disjoint directed edges of the single oriented circle $\widetilde{D}_j$. **On any oriented circle, there is a unique cyclic ordering of two disjoint directed edges.** Walking forward along $\widetilde{D}_j$ from $(y_a, z(y_a))$ must first encounter the unique other deleted edge $\widetilde{e}_b$ at its tail $(x_b, z(x_b))$, and walking forward from $(y_b, z(y_b))$ must hit $(x_a, z(x_a))$. Thus deleting $\widetilde{e}_a, \widetilde{e}_b$ breaks $\widetilde{D}_j$ into exactly two paths covering $V(D_j) \times \mathbb{Z}_{p^k}$ and pairing
     $$(y_a, z(y_a)) \longleftrightarrow (x_b, z(x_b)), \qquad (y_b, z(y_b)) \longleftrightarrow (x_a, z(x_a)),$$
     which is **identical** to the endpoint pairing of $D_j \setminus \{e_a, e_b\}$ in the base graph $Q$ — completely independent of $z(x_a), z(x_b), p, k, \vec{\alpha}, \vec{\beta}$!

   Contracting each path component of $\widetilde{D}_j \setminus \widetilde{K}$ (for $j = 1, \dots, s$) to its pair of endpoints yields a $2$-regular graph on the $2R$ lifted endpoints that is **graph-isomorphic** (via the bijection $(w, z(w)) \mapsto w$) to the corresponding contraction of the base graph $\Gamma = \mathcal{F} \triangle K$. Since $\Gamma$ is connected (one single cycle), $\widetilde{\Gamma}$ is connected — i.e., **one single Hamiltonian cycle of length $q \cdot p^k$**. $\blacksquare$

#### Remark (Automatic $\beta$-Solvability when $r = 1, t = 1$)
When $\bar{S}_0 = \{a, a^{-1}, t\}$ ($r = 1$ non-involution pair, $1$ involution $t$, as in Orbits #12, #11, #10), every non-involution edge in $K$ contributes $\pm 1 \equiv 1 \pmod 2$ to the $\alpha$-sum $\sum (\mathrm{wt}_\alpha(f_i) - \mathrm{wt}_\alpha(e_i))$. Hence $\alpha$-balance ($\sum = 0$) forces the number of non-involution edges in $K$ to be **even**. Since $K$ has $2R$ (even) total edges, the number of $t$-edges in $K$ is automatically **even** ($2c$). Because all $e_i$ are distinct edges of $\mathcal{F}$ and all $f_i$ are outside $\mathcal{F}$, all $2c$ involution-edge signs in $K$ are independent; assigning $+1$ contribution to $c$ of them and $-1$ contribution to the other $c$ makes the $\beta$-sum vanish **identically in $\mathbb{Z}[\alpha, \beta]$**.

---

### Lemma P1.2 (Fixed-Modulus Multi-Sheet Zero-Voltage Merge Lemma — Resolving $p = 3$ on Orbit #12 for All $k \ge 1$)
*Suppose $Q$ admits a spanning $2$-factor $\mathcal{F} = \{D_1, \dots, D_s\}$ of pure non-involution cycles (no involution edges inside $\mathcal{F}$) where every $D_j$ has length $d$ and constant winding $w(D_j) = d \in \mathbb{Z}_{>0}$ along a single generator $a$ (with lift $(a, \alpha)$, $\gcd(\alpha, p) = 1$), and suppose $p = d$ is prime (in our application, $d = p = 3$ on the $20$ $a$-triangles of Orbit #12).*
1. *For **every $k \ge 1$**, $\gcd(v(D_j), p^k) = \gcd(p \alpha, p^k) = p$ is **constant** (independent of $k$, $\alpha$, and $\beta \in p\mathbb{Z}_{p^k}$!). Thus each $D_j$ lifts to **exact $p$ vertex-disjoint simple cycles** $\widetilde{D}_j^{(0)}, \dots, \widetilde{D}_j^{(p-1)}$ of length $p^k$, where $(q_{j, \ell}, z)$ ($q_{j,\ell} = q_{j,0} a^\ell$, $0 \le \ell < p$) lies in component*
   $$\mathrm{comp}(q_{j,\ell}, z) = \bigl(j,\; (z \alpha^{-1} - \ell) \bmod p\bigr) \in \{0, \dots, s-1\} \times \mathbb{Z}_p.$$
2. *Let $K = (e_0, f_0, \dots, e_{sp-1}, f_{sp-1})$ be a closed alternating walk of length $2sp$ (where each $e_i = (u_i \to v_i)$ is an $a^{\pm 1}$-edge with weight $s_i \alpha$, $s_i \in \{\pm 1\}$, and each $f_i = (u_i \to v_{i+1})$ is a $t$-bridge with chosen weight $\varepsilon_i \beta$, $\varepsilon_i \in \{\pm 1\}$) such that:*
   - *$\sum_{i=0}^{sp-1} s_i = 0$ and $\sum_{i=0}^{sp-1} \varepsilon_i = 0$ (exact zero-voltage identity in $\mathbb{Z}[\alpha, \beta]$), and*
   - *Defining cumulative $\alpha$-heights $H_0 = 0$ and $H_{i+1} = H_i - s_i$, the $sp$ pairs $\bigl(j(v_i),\; (H_i - \ell(v_i)) \bmod p\bigr)$ ($i = 0, \dots, sp-1$) visit **all $sp$ distinct elements** of $\{0, \dots, s-1\} \times \mathbb{Z}_p$ **exactly once**.*

*Then $\widetilde{\mathcal{F}} \triangle \widetilde{K}$ is a single Hamiltonian cycle of $\mathrm{Cay}(Q \times \mathbb{Z}_{p^k}, S_0)$ of length $q \cdot p^k$ for **every $k \ge 1$**, **every $\alpha \in (\mathbb{Z}_{p^k})^\times$**, and **every $\beta \in p\mathbb{Z}_{p^k}$**.*

#### Proof of Lemma P1.2
At step $i$, the lifted height is $z(v_i) = H_i \alpha + B_i \beta \pmod{p^k}$ where $B_i = \sum_{m < i} \varepsilon_m$. Because $p \mid \beta$, we have $B_i \beta \equiv 0 \pmod p$, so
$$z(v_i) \alpha^{-1} \equiv H_i \pmod p$$
holds **independently of $k \ge 1$, $\alpha \in (\mathbb{Z}_{p^k})^\times$, and $\beta \in p\mathbb{Z}_{p^k}$**! Thus $\widetilde{e}_i = \{(u_i, z(u_i)), (v_i, z(v_i))\}$ lies in the lifted cycle $\widetilde{D}_{j(v_i)}^{(r_i)}$ with $r_i = (H_i - \ell(v_i)) \bmod p$. Since all $sp$ pairs $(j(v_i), r_i)$ are pairwise distinct, $\widetilde{K}$ deletes **exactly one edge from each of the $sp$ vertex-disjoint cycles** of $\widetilde{\mathcal{F}}$ (hence all $2sp$ endpoints $(v_i, z(v_i)), (u_i, z(u_i))$ are pairwise distinct vertices of $Q \times \mathbb{Z}_{p^k}$, even at $k = 1$!). Deleting $\widetilde{e}_i$ turns $\widetilde{D}_{j(v_i)}^{(r_i)}$ into a single Hamiltonian path $\widetilde{P}_i : (v_i, z(v_i)) \to (u_i, z(u_i))$, and the $sp$ bridge edges $\widetilde{f}_i$ link them cyclically into one single Hamiltonian cycle
$$(v_0, 0) \xrightarrow{\widetilde{P}_0} (u_0, z(u_0)) \xrightarrow{\widetilde{f}_0} (v_1, z(v_1)) \xrightarrow{\widetilde{P}_1} \dots \xrightarrow{\widetilde{P}_{sp-1}} (u_{sp-1}, z(u_{sp-1})) \xrightarrow{\widetilde{f}_{sp-1}} (v_0, 0)$$
closing at exact height $z(v_{sp}) = H_{sp}\alpha + B_{sp}\beta = 0$. $\blacksquare$

---

## 3. Explicit Machine-Verified Certificates for All 4 Obstructed $A_5$ Orbits

All 6 certificates below are stored in [`theory/a5_splice_certs.json`](theory/a5_splice_certs.json) and independently verified symbolically in $\mathbb{Z}[\vec{\alpha}, \beta]$ by [`theory/a5_multicycle_splice.js`](theory/a5_multicycle_splice.js).

### Master Coverage Table

| Cert ID | $A_5$ Orbit & Graph | Single-Cycle Obstruction | Spanning $2$-Factor $\mathcal{F}$ (or Multi-Sheet Cover) | Component Windings $w(D_j)$ | Bad Odd Primes $\mathrm{bad}(G)$ | Single Zero-Voltage Merge $K$ | $\max m_j$ | Exact Zero-Voltage Check |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `orbit12_p_ge_5` | **Orbit #12** (`[1,3,9]`, Truncated Dodecahedron) | ALL odd $p \ge 3$ ($w \equiv 0$) | **20 $a$-triangles** ($20 \times C_3$) | All $+3$ | $\{3\}$ | **20-way** (20 $a$-edges + 20 $t$-edges; dodecahedron Ham cycle!) | **1** | $\sum_\alpha = 0,\; \sum_\beta = 0$ |
| `orbit12_p_eq_3` | **Orbit #12** (`[1,3,9]`, Truncated Dodecahedron) | $p = 3$ ($A_5 \times \mathbb{Z}_{3^k}$) | **60 lifted $a$-triangles** $\{(T_j, r)\}_{r \in \mathbb{Z}_3}$ | $\gcd(3\alpha, 3^k) = 3$ (all $k \ge 1$) | $\emptyset$ at $p=3$ | **60-way** (60 $a$-edges + 60 $t$-edges; Lemma P1.2!) | **1** | $\sum_\alpha = 0,\; \sum_\beta = 0$ |
| `orbit11_p29_and_p_ne_5` | **Orbit #11** (`[6,9,13]`, Truncated Icosahedron) | $p = 29$ only (SNF `[29]`) | **12 $a$-pentagons** ($12 \times C_5$) | All $+5$ | $\{5\}$ ($29 \notin \{5\}$!) | **16-way** (16 $a$-edges + 16 $t$-edges; $m_j \in \{1, 2\}$) | **2** | $\sum_\alpha = 0,\; \sum_\beta = 0$ |
| `orbit10_all_odd_primes` | **Orbit #10** (`[2,9,25]`, Genus-4 $(2,5,5)$) | $p = 19$ only (SNF `[19]`) | **6 mixed $10$-cycles** ($6 \times C_{10}$) | $+2, +2, -2, -2, -2, -2$ | **$\emptyset$ (ALL odd $p \ge 3$!)** | **6-way** (6 $t$-edges deleted + 6 $a^{\pm 1}$-bridges) | **1** | $\sum_\alpha = 0,\; \sum_\beta = 0$ |
| `orbit17_12_pentagons` | **Orbit #17** (`[2,8,25,41]`, Planar $(3,5,2)$) | $p = 29$, $\vec{\alpha} \propto (4,1)$ | **12 $a$-pentagons** ($12 \times C_5$) | All $(5, 0)$; $4w_1+w_2 = 20 \not\equiv 0 \pmod{29}$ | $29 \nmid 20$ | **12-way** (12 $a^{\pm 1}$-edges + 12 $b^{\pm 1}$-bridges) | **1** | $\sum_{\vec{\alpha}} = (0,0)$ |
| `orbit17_20_triangles` *(bonus)* | **Orbit #17** (`[2,8,25,41]`, Planar $(3,5,2)$) | $p = 29$, $\vec{\alpha} \propto (4,1)$ | **20 $b$-triangles** ($20 \times C_3$) | All $(0, 3)$; $4w_1+w_2 = 3 \not\equiv 0 \pmod{29}$ | $29 \nmid 3$ | **20-way** (20 $b^{\pm 1}$-edges + 20 $a^{\pm 1}$-bridges) | **1** | $\sum_{\vec{\alpha}} = (0,0)$ |

### Complete Prime-by-Prime Coverage Proof Across All 4 Obstructed Orbits

1. **Orbit #12 (Truncated Dodecahedron — ALL odd primes $p \ge 3$, ALL $k \ge 1$):**
   - **Remarkable Stokes–Euler Duality for $p \ge 5$:** The very Stokes–Euler identity that forces every Hamiltonian cycle of the Truncated Dodecahedron to have winding $w(\bar{C}) = 0$ (10 left turns and 10 right turns around the dodecahedron) directly yields a **single 20-way zero-voltage merge** $K$ on the 20 $a$-triangles! Each $a$-triangle has winding $w(T_j) = +3$, so $\mathrm{bad}(\text{orbit12\_p\_ge\_5}) = \{3\}$. Thus **every odd prime $p \ge 5$ (including $p = 5, 7, 11, \dots$) and every $k \ge 1$** is covered by Lemma P1.1.
   - **Exact Closure at $p = 3$ ($A_5 \times \mathbb{Z}_{3^k}$, ALL $k \ge 1$):** At $p = 3$, $\gcd(3\alpha, 3^k) = 3$ for *every* $k \ge 1$, splitting the 20 $a$-triangles into **exactly 60** lifted cycles $\{(T_j, r) : 0 \le j < 20,\; r \in \mathbb{Z}_3\}$ regardless of $k$. Certificate `orbit12_p_eq_3` gives an explicit **60-way zero-voltage merge** (30 steps of $+\alpha$, 30 steps of $-\alpha$; 30 bridges of $+\beta$, 30 bridges of $-\beta$) hitting all 60 mod-$3$ components **exact once**. By Lemma P1.2, **$p = 3$ and every $k \ge 1$** is unconditionally covered.
   - **Total uncovered odd primes for Orbit #12:** $\{3\} \setminus \{3\} = \mathbf{\emptyset}$!

2. **Orbit #11 (Truncated Icosahedron — ALL odd primes $p \ge 3$, ALL $k \ge 1$):**
   - Single-cycle lifting (SNF `[29]`) covers every odd prime $p \neq 29$ (in particular $p = 5$).
   - Certificate `orbit11_p29_and_p_ne_5` uses the **12 $a$-pentagons** (all $w = +5$, so $\mathrm{bad} = \{5\}$ and **$29 \notin \{5\}$**!) and a single **16-way zero-voltage alternating cycle** $K$ (16 $a$-edges deleted with 8 of $+\alpha$ and 8 of $-\alpha$; 16 $t$-bridges added with 8 of $+\beta$ and 8 of $-\beta$) having pentagon deletion multiplicities
     $$(m_0, m_1, \dots, m_{11}) = (2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2) \in \{1, 2\}^{12}.$$
     By Lemma P1.1 (Circle $2$-Cut Topological Invariance), this covers every odd prime $p \neq 5$ — in particular **$p = 29$ for all $k \ge 1$ and all $\beta \in 29\mathbb{Z}_{29^k}$**.
   - **Total uncovered odd primes for Orbit #11:** $\{29\} \cap \{5\} = \mathbf{\emptyset}$!

3. **Orbit #10 (Genus-4 $(2,5,5)$ — ALL odd primes $p \ge 3$, ALL $k \ge 1$):**
   - Single-cycle lifting (SNF `[19]`) covers every odd prime $p \neq 19$.
   - Certificate `orbit10_all_odd_primes` uses **6 mixed 10-cycles** with windings $(+2, +2, -2, -2, -2, -2)$ — every winding is a **power of $2$**, so **$\mathrm{bad} = \emptyset$**! They are merged in one shot by a **6-way zero-voltage merge** deleting 6 $t$-edges (three $-\beta$, three $+\beta$) and adding 6 $a^{\pm 1}$-bridges (three $+\alpha$, three $-\alpha$):
     $$e_0 = (9 \to 0,\; -\beta),\; f_0 = (9 \to 18,\; +\alpha),\; e_1 = (16 \to 18,\; -\beta),\; f_1 = (16 \to 45,\; -\alpha),\; e_2 = (53 \to 45,\; -\beta),\; f_2 = (53 \to 40,\; +\alpha),$$
     $$e_3 = (56 \to 40,\; +\beta),\; f_3 = (56 \to 47,\; -\alpha),\; e_4 = (11 \to 47,\; +\beta),\; f_4 = (11 \to 21,\; +\alpha),\; e_5 = (2 \to 21,\; +\beta),\; f_5 = (2 \to 0,\; -\alpha).$$
     By Lemma P1.1, this single certificate covers **$p = 19$ (and in fact every odd prime $p \ge 3$) for all $k \ge 1$ and all $\beta \in p\mathbb{Z}_{p^k}$**.
   - **Total uncovered odd primes for Orbit #10:** $\{19\} \cap \emptyset = \mathbf{\emptyset}$!

4. **Orbit #17 (Planar $(3,5,2)$, $r = 2$, no involutions — ALL odd primes $p \ge 3$, ALL $k \ge 1$):**
   - Single-cycle lifting (SNF `[1, 58]`, certified windings $(17, 19)$ and $(5, 9)$) has full rank $2$ over $\mathbb{F}_p$ for every odd prime $p \neq 29$, and at $p = 29$ has 1D kernel spanned by $\vec{\alpha} \propto (4, 1) \pmod{29}$ (verified: $17\cdot 4 + 19\cdot 1 = 87 = 3\cdot 29 \equiv 0$, $5\cdot 4 + 9\cdot 1 = 29 \equiv 0 \pmod{29}$).
   - Along the obstructed direction $\vec{\alpha} \equiv c(4, 1) \pmod{29}$ ($c \not\equiv 0 \pmod{29}$), certificate `orbit17_12_pentagons` uses the **12 $a$-pentagons** (all $w = (5, 0)$), whose lifted voltage mod $29$ is
     $$(5, 0) \cdot c(4, 1) = 20 c \not\equiv 0 \pmod{29},$$
     merged by **one single 12-way zero-voltage merge** (12 $a^{\pm 1}$-edges summing to $0$ + 12 $b^{\pm 1}$-bridges summing to $0$, exact $(0, 0) \in \mathbb{Z}^2$). (Secondary certificate `orbit17_20_triangles` independently gives $20$ $b$-triangles with $(0, 3) \cdot c(4, 1) = 3c \not\equiv 0 \pmod{29}$ and a single 20-way zero-voltage merge.)
   - **Total uncovered odd prime directions for Orbit #17:** $\mathbf{\emptyset}$!

This completes the **unconditional proof of Theorem 1.1** for all $20/20$ $\mathrm{Aut}(A_5)$-orbits and all odd prime powers $p^k$ ($p \ge 3, k \ge 1$). $\blacksquare$

---

## 4. Concrete End-to-End Materialization & Verification Suite (23/23 Passed, Up to Order 50,460)

To verify zero indexing, sign, or modular-arithmetic bugs, `theory/a5_multicycle_splice.js` deterministically materializes the **exact $60 p^k$-vertex Hamiltonian cycle** directly from `theory/a5_splice_certs.json` using ONLY Lemmas P1.1 and P1.2, and independently checks (i) exact length $60 p^k$, (ii) every vertex of $A_5 \times \mathbb{Z}_{p^k}$ visited exactly once, and (iii) every consecutive step belongs to $S_0$:

| # | Test Case | Certificate Used | $p^k$ | Group Order $60 p^k$ | Lift $(\vec{\alpha}, \beta)$ | Initial Lifted Cycles | Merge Arity | Time | Status |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: | :---: |
| 1 | Orbit #12 on $A_5 \times \mathbb{Z}_3$ | `orbit12_p_eq_3` | $3$ | 180 | $\alpha=1, \beta=0$ | 60 | 60 | 5 ms | **PASS** |
| 2 | Orbit #12 on $A_5 \times \mathbb{Z}_3$ | `orbit12_p_eq_3` | $3$ | 180 | $\alpha=2, \beta=0$ | 60 | 60 | 1 ms | **PASS** |
| 3 | Orbit #12 on $A_5 \times \mathbb{Z}_9$ *(non-zero $\beta$)* | `orbit12_p_eq_3` | $3^2$ | 540 | $\alpha=1, \mathbf{\beta=3}$ | 60 | 60 | 4 ms | **PASS** |
| 4 | Orbit #12 on $A_5 \times \mathbb{Z}_9$ *(non-zero $\beta$)* | `orbit12_p_eq_3` | $3^2$ | 540 | $\alpha=2, \mathbf{\beta=6}$ | 60 | 60 | 1 ms | **PASS** |
| 5 | Orbit #12 on $A_5 \times \mathbb{Z}_{27}$ *($k=3$, non-zero $\beta$)* | `orbit12_p_eq_3` | $3^3$ | 1,620 | $\alpha=5, \mathbf{\beta=6}$ | 60 | 60 | 3 ms | **PASS** |
| 6 | Orbit #12 on $A_5 \times \mathbb{Z}_5$ | `orbit12_p_ge_5` | $5$ | 300 | $\alpha=1, \beta=0$ | 20 | 20 | 0 ms | **PASS** |
| 7 | Orbit #12 on $A_5 \times \mathbb{Z}_7$ | `orbit12_p_ge_5` | $7$ | 420 | $\alpha=1, \beta=0$ | 20 | 20 | 1 ms | **PASS** |
| 8 | Orbit #12 on $A_5 \times \mathbb{Z}_{11}$ | `orbit12_p_ge_5` | $11$ | 660 | $\alpha=1, \beta=0$ | 20 | 20 | 2 ms | **PASS** |
| 9 | Orbit #12 on $A_5 \times \mathbb{Z}_{25}$ *(non-zero $\beta$)* | `orbit12_p_ge_5` | $5^2$ | 1,500 | $\alpha=1, \mathbf{\beta=5}$ | 20 | 20 | 2 ms | **PASS** |
| 10 | Orbit #12 on $A_5 \times \mathbb{Z}_{25}$ *(non-zero $\beta$)* | `orbit12_p_ge_5` | $5^2$ | 1,500 | $\alpha=3, \mathbf{\beta=10}$ | 20 | 20 | 12 ms | **PASS** |
| 11 | Orbit #11 on $A_5 \times \mathbb{Z}_{29}$ | `orbit11_p29_and_p_ne_5` | $29$ | 1,740 | $\alpha=1, \beta=0$ | 12 | 16 | 94 ms | **PASS** |
| 12 | Orbit #11 on $A_5 \times \mathbb{Z}_{29}$ | `orbit11_p29_and_p_ne_5` | $29$ | 1,740 | $\alpha=7, \beta=0$ | 12 | 16 | 127 ms | **PASS** |
| 13 | Orbit #11 on $A_5 \times \mathbb{Z}_{841}$ *(non-zero $\beta$)* | `orbit11_p29_and_p_ne_5` | $29^2$ | **50,460** | $\alpha=1, \mathbf{\beta=29}$ | 12 | 16 | 209 ms | **PASS** |
| 14 | Orbit #11 on $A_5 \times \mathbb{Z}_{841}$ *(non-zero $\beta$)* | `orbit11_p29_and_p_ne_5` | $29^2$ | **50,460** | $\alpha=7, \mathbf{\beta=58}$ | 12 | 16 | 233 ms | **PASS** |
| 15 | Orbit #10 on $A_5 \times \mathbb{Z}_{19}$ | `orbit10_all_odd_primes` | $19$ | 1,140 | $\alpha=1, \beta=0$ | 6 | 6 | 1 ms | **PASS** |
| 16 | Orbit #10 on $A_5 \times \mathbb{Z}_{19}$ | `orbit10_all_odd_primes` | $19$ | 1,140 | $\alpha=5, \beta=0$ | 6 | 6 | 1 ms | **PASS** |
| 17 | Orbit #10 on $A_5 \times \mathbb{Z}_{361}$ *(non-zero $\beta$)* | `orbit10_all_odd_primes` | $19^2$ | **21,660** | $\alpha=1, \mathbf{\beta=19}$ | 6 | 6 | 132 ms | **PASS** |
| 18 | Orbit #10 on $A_5 \times \mathbb{Z}_{361}$ *(non-zero $\beta$)* | `orbit10_all_odd_primes` | $19^2$ | **21,660** | $\alpha=4, \mathbf{\beta=38}$ | 6 | 6 | 27 ms | **PASS** |
| 19 | Orbit #17 on $A_5 \times \mathbb{Z}_{29}$ *(kernel dir)* | `orbit17_12_pentagons` | $29$ | 1,740 | $\vec{\alpha}=(4, 1)$ | 12 | 12 | 2 ms | **PASS** |
| 20 | Orbit #17 on $A_5 \times \mathbb{Z}_{29}$ *(kernel dir)* | `orbit17_12_pentagons` | $29$ | 1,740 | $\vec{\alpha}=(12, 3)$ | 12 | 12 | 3 ms | **PASS** |
| 21 | Orbit #17 on $A_5 \times \mathbb{Z}_{841}$ *(kernel dir)* | `orbit17_12_pentagons` | $29^2$ | **50,460** | $\vec{\alpha}=(4, 1)$ | 12 | 12 | 213 ms | **PASS** |
| 22 | Orbit #17 on $A_5 \times \mathbb{Z}_{841}$ *(shifted kernel)* | `orbit17_12_pentagons` | $29^2$ | **50,460** | $\vec{\alpha}=(33, 1)$ | 12 | 12 | 65 ms | **PASS** |
| 23 | Orbit #17 (20-tri) on $A_5 \times \mathbb{Z}_{29}$ *(kernel dir)* | `orbit17_20_triangles` | $29$ | 1,740 | $\vec{\alpha}=(4, 1)$ | 20 | 20 | 1 ms | **PASS** |

---

## 5. Final Upgraded Theorem C (All Five Perfect Non-Solvable Base Groups)

Combining our Multi-Cycle Splicing resolution of $A_5$ (Theorem 1.1) with the baseline winding-lattice unimodularity certificates for $\mathrm{SL}(2,5), \mathrm{PSL}(2,7), \mathrm{SL}(2,7), A_6$ (`theory/lifting_certs/master_summary.json`), we obtain the complete, unconditional five-group infinite-family theorem:

### Upgraded Theorem C (Unconditional Infinite Non-Solvable Prime-Power Family Theorem)
*Let $Q \in \{A_5,\, \mathrm{SL}(2, 5),\, \mathrm{PSL}(2, 7),\, \mathrm{SL}(2, 7),\, A_6\}$ (all five smallest finite perfect groups), and let $p^k$ be **any odd prime power** ($p \ge 3$ prime, $k \ge 1$). Then **every** connected undirected Cayley graph on $Q \times \mathbb{Z}_{p^k}$ has a Hamiltonian cycle.*

| Perfect Group $Q$ | Order | $\mathrm{Aut}(Q)$-Orbits | Total MSGS | Ham-Connected Paths Certified | Single-Cycle Winding Unimodular ($\mathrm{odd}(d_r)=1$) | Zero-Voltage $2$-Factor Merge Certs | Unconditional Coverage ($Q \times \mathbb{Z}_{p^k}$, all odd $p^k$) |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: | :---: |
| **$A_5 \cong \mathrm{PSL}(2, 5)$** | **60** | **20** | **1,095** | **577 (20/20)** | **16 / 20** | **6 certs (4/4 Stokes orbits!)** | **100% ALL odd $p^k$ ($p \ge 3, k \ge 1$)** |
| $\mathrm{SL}(2, 5)$ | 120 | 45 | 2,380 | 2,455 (45/45) | 45 / 45 | — | **100% ALL odd $p^k$ ($p \ge 3, k \ge 1$)** |
| $\mathrm{PSL}(2, 7)$ | 168 | 48 | 7,714 | 3,969 (48/48) | 48 / 48 | — | **100% ALL odd $p^k$ ($p \ge 3, k \ge 1$)** |
| $\mathrm{SL}(2, 7)$ | 336 | 150 | 27,468 | 27,767 (150/150) | 150 / 150 | — | **100% ALL odd $p^k$ ($p \ge 3, k \ge 1$)** |
| $A_6 \cong \mathrm{PSL}(2, 9)$ | 360 | 156 | 123,510 | 31,764 (156/156) | 156 / 156 | — | **100% ALL odd $p^k$ ($p \ge 3, k \ge 1$)** |
| **Total (Upgraded Theorem C)** | | **419** | **162,167** | **66,532 (100%)** | **415 / 419** | **+4/4 = 419 / 419 (100%)** | **100% UNCONDITIONAL FOR ALL 5 GROUPS** |

*(Honest scope reminder: As noted in Section 4.2 of `paper/main.tex`, Upgraded Theorem C holds strictly for all odd prime powers $p^k$ ($p \ge 3, k \ge 1$) on the direct products $Q \times \mathbb{Z}_{p^k}$; the prime $p = 2$ with arbitrary $2^k$, general composite odd orders $n = p_1 p_2$, and non-split central extensions $3^k . A_6$ remain outside this theorem's scope. Note also that since $|M(A_5)| = 2$, every central extension of $A_5$ by $\mathbb{Z}_{p^k}$ for odd $p$ splits automatically!)*
