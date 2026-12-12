# Weakened Bridge-Endpoint Spliceability and Unconditional Algebraic Borel Fiber Theorems for $\mathrm{PSL}(2, q)$ ($q \ge 7$)

**Verification Script:** [`theory/borel_prime_proof_verify.js`](../theory/borel_prime_proof_verify.js)  
**Machine-Verified Data:** [`theory/borel_prime_results.json`](../theory/borel_prime_results.json)

---

## Executive Summary of Rigorous Results & Honest Boundaries

In [`paper/main.tex`](../paper/main.tex), **Theorem A** establishes that for every prime power $q \ge 7$, $\mathrm{Cay}(\mathrm{PSL}(2, q), S)$ admits a deterministic 1-pass Borel coset-lifted Hamiltonian cycle whenever $S_B = S \cap B_q$ generates the Borel subgroup $B_q$ and $\mathrm{Cay}(B_q, S_B)$ is **Hamiltonian-connected** (or **Hamiltonian-laceable** when $q \equiv 1 \pmod 4$ and $\mathrm{Cay}(B_q, S_B)$ is bipartite).

Here we achieve three sharp theoretical advances and expand exhaustive machine verification to **9 Borel groups up to order 300 (62 / 62 $\mathrm{Aut}(B_q)$-orbits, 22,940 MSGS, 6,909 explicitly verified HC/HL paths, zero exceptions)**:

1. **Lemma 2.1 (Weakened Bridge-Endpoint Spliceability / Torus-Coset Reachability Criterion — ALL Prime Powers $q \ge 7$):** We prove via the Pigeonhole Principle that Theorem A does **not** require full Hamiltonian-connectedness or Hamiltonian-laceability of $\mathrm{Cay}(B_q, S_B)$. It suffices that in every left coset $O = b T'$ of every conjugate torus $T' = u T u^{-1}$ in $B_q$, at least $\lfloor k/2 \rfloor + 1$ vertices (or, in bipartite $q \equiv 1 \pmod 4$, at least $\lfloor k/4 \rfloor + 1$ vertices of odd $\chi$-sign) are reachable from $1$ by a Hamiltonian path in $\mathrm{Cay}(B_q, S_B)$. In particular, **completely reaching $\ge \lfloor k/2 \rfloor + 1$ non-trivial $U_q$-cosets** (resp. $\ge \lfloor k/4 \rfloor + 1$ odd $U_q$-cosets)—without ever needing to reach any vertex in the identity coset $U_q$—suffices unconditionally.
2. **Theorem 2.2 (100% Unconditional Elimination of the Borel Fiber Hypothesis in Case I — ALL Primes $p \ge 7$):** We classify all minimal symmetric generating sets (MSGS) of $B_p = U_p \rtimes C_{(p-1)/2}$ ($p \ge 7$ prime) into **Case I** ($S_B \cap U_p \neq \emptyset$), **Subcase IIa** ($S_B \cap U_p = \emptyset$, $\pi|_{S_B}$ non-injective — proved always rank $2$, degree $4$), and **Subcase IIb** ($S_B \cap U_p = \emptyset$, $\pi|_{S_B}$ injective, $|S_B| \ge 3$). Using our **Two-Column 8-Shift Lemma**, **Universal Zipper Return Lemma**, and **Cauchy–Davenport / Vosper / Chen–Quimpo**, we prove **100% unconditionally for every prime $p \ge 7$** that **every Case I generating set** satisfies Bridge-Endpoint Spliceability. Consequently, **for every prime $p \ge 7$, whenever $S \cap B_p$ generates $B_p$ and contains at least one element of order $p$, $\mathrm{Cay}(\mathrm{PSL}(2, p), S)$ unconditionally admits an explicit deterministic 1-pass Borel coset-lifted Hamiltonian cycle**.
3. **Theorem 3.1 (100% Unconditional Elimination of the Borel Fiber Hypothesis for ALL Prime Powers $q = p^f \ge 7$ When $\langle S_B \cap U_q \rangle = U_q$):** Using Chen–Quimpo (1981) on $U_q \cong \mathbb{Z}_p^f$, an inductive column-splicing construction, and (for $q = 2^f \ge 8$) the distinctness of twisted $\mathbb{F}_2$-linear bipartition functionals $\phi_j(y) = \phi_0(\lambda^{-j} y)$, we prove **100% unconditionally** that for every prime power $q = p^f \ge 7$, whenever $S_B \cap U_q$ generates $U_q$, every non-trivial $U_q$-coset is completely reachable from $1$, so Theorem A holds unconditionally.
4. **Partial Unconditional Results & Honest Open Boundaries (Subcases IIa, IIb, and Minimal Prime-Power Case I):**
   - For **Subcase IIa** when $p \equiv 1 \pmod 4$ ($k$ even, bipartite), our deterministic $2p$-cycle subset-sum construction + Dias da Silva–Hamidoune (1994) unconditionally proves 100% reachability of **both** odd cosets $j^* \in \{1, k-1\}$ for all primes $p \ge 13$ (which already satisfies Lemma 2.1 unconditionally for $p = 13$, where $\lfloor 6/4 \rfloor + 1 = 2$).
   - A **general all-primes proof** of Bridge-Endpoint Spliceability for arbitrary Subcase IIa ($p \ge 17$ needing $\ge 3$ odd cosets, or $p \equiv 3 \pmod 4$ odd $k$), Subcase IIb (particularly cubic generating sets $S_B = \{s_1^{\pm 1}, t\}$ with an involution $t$, where we prove pure $T_0$-cycle-hopping is algebraically impossible), and minimal Case I for non-prime $q = p^f$ ($f \ge 2$, where $S_B \cap U_q$ has rank $1$ and does not generate $U_q$) remains open in full generality—while exhaustive computation confirms **100% full HC/HL with zero exceptions** across every single orbit of $B_7, B_8, B_9, B_{11}, B_{13}, B_{16}, B_{17}, B_{19}, B_{25}$.

---

## 1. Affine Structure of $B_q$ and Lemma 2.1 (Weakened Bridge-Endpoint Spliceability)

Let $q = p^f \ge 7$ be a prime power, $d = \gcd(2, q - 1)$, and $k = (q - 1)/d \ge 3$. The Borel subgroup $B_q \le \mathrm{PSL}(2, q)$ of order $q k$ consists of projective upper-triangular matrices $\pm \begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}$ ($a \in \mathbb{F}_q^\times / \{\pm 1\}$, $b \in \mathbb{F}_q$). Writing $u_y = \pm \begin{pmatrix} 1 & y \\ 0 & 1 \end{pmatrix}$ ($y \in \mathbb{F}_q$) and $d_a = \pm \begin{pmatrix} a & 0 \\ 0 & a^{-1} \end{pmatrix}$, we have $d_a u_y d_a^{-1} = u_{a^2 y}$. Because $a \mapsto a^2$ is a group isomorphism from $\mathbb{F}_q^\times / \{\pm 1\}$ onto the multiplicative subgroup $K_q := (\mathbb{F}_q^\times)^2 \cong C_k$ (for odd $q$, and Frobenius $\mathbb{F}_q^\times \xrightarrow{\sim} \mathbb{F}_q^\times$ for $q = 2^f$), fixing a generator $\lambda$ of $K_q$ identifies $B_q$ with the 1-dimensional affine semidirect product
$$B_q \cong U_q \rtimes K_q = \mathbb{F}_q \times \mathbb{Z}_k, \qquad (y_1, j_1) \cdot (y_2, j_2) = \bigl(y_1 + \lambda^{j_1} y_2,\;\; (j_1 + j_2) \bmod k\bigr),$$
with identity $1 = (0, 0)$, unipotent radical $U_q = \mathbb{F}_q \times \{0\}$, diagonal torus $T = \{0\} \times \mathbb{Z}_k$, and canonical quotient projection $\pi : B_q \to B_q / U_q \cong \mathbb{Z}_k$, $\pi(y, j) = j$.

For any symmetric generating set $S_B = S_B^{-1}$ of $B_q$, define the **Hamiltonian-reachable set** from $1$:
$$R(B_q, S_B) := \bigl\{\, h \in B_q \setminus \{1\} : \text{there exists a Hamiltonian path from } 1 \text{ to } h \text{ in } \mathrm{Cay}(B_q, S_B) \,\bigr\}.$$

### Lemma 2.1 (Weakened Bridge-Endpoint Spliceability / Torus-Coset Reachability Criterion)
*Let $q = p^f \ge 7$ be a prime power ($k = (q - 1)/d \ge 3$), and let $S = S^{-1}$ generate $\mathrm{PSL}(2, q)$ with $S_B := S \cap B_q$ generating $B_q$. Fix any bridge generator $w \in S \setminus B_q$, and denote the conjugate diagonal tori $T_w := B_q \cap w B_q w^{-1}$ and $T_{w^{-1}} := B_q \cap w^{-1} B_q w$.*

- **Case A (Non-bipartite fiber):** *Suppose that for every left coset $O = b T'$ with $b \in B_q$ and $T' \in \{T_w, T_{w^{-1}}\}$,*
  $$\bigl|\, R(B_q, S_B) \cap O \,\bigr| \;\ge\; \left\lfloor \frac{k}{2} \right\rfloor + 1.$$
  *Then $\mathrm{Cay}(\mathrm{PSL}(2, q), S)$ admits an explicit 1-pass Borel coset-lifted Hamiltonian cycle.*
- **Case B (Bipartite fiber, $q \equiv 1 \pmod 4$, $k = (q-1)/2 \ge 4$ even):** *Let $\chi : B_q \to \{\pm 1\}$ be the unique surjective sign character ($\chi(y, j) = (-1)^j$), and for any torus coset $O = b T'$ set $O^- := \{h \in O : \chi(h) = -1\}$ ($|O^-| = k/2$). Suppose that for every left coset $O = b T'$ with $b \in B_q$ and $T' \in \{T_w, T_{w^{-1}}\}$,*
  $$\bigl|\, R(B_q, S_B) \cap O^- \,\bigr| \;\ge\; \left\lfloor \frac{k}{4} \right\rfloor + 1.$$
  *Then $\mathrm{Cay}(\mathrm{PSL}(2, q), S)$ admits an explicit 1-pass Borel coset-lifted Hamiltonian cycle.*

**Proof.** First observe that $R := R(B_q, S_B)$ is symmetric ($R = R^{-1}$): if $(v_0 = 1, v_1, \dots, v_{N-1} = h)$ is a Hamiltonian path in $\mathrm{Cay}(B_q, S_B)$, then left-translating the reversed path by $h^{-1}$ gives $(1, h^{-1} v_{N-2}, \dots, h^{-1})$, which is a valid Hamiltonian path $1 \to h^{-1}$ since $(h^{-1} v_i)^{-1}(h^{-1} v_{i-1}) = (v_{i-1}^{-1} v_i)^{-1} \in S_B^{-1} = S_B$. Moreover, by left-invariance of $\mathrm{Cay}(B_q, S_B)$, a coset $C_z = g_z B_q$ admits a Hamiltonian path $u \to v$ if and only if $u^{-1} v \in R$.

Since $w \notin B_q$, the point $z_w := w(\infty)$ lies in $\mathbb{F}_q$, so $T_w = B_q \cap w B_q w^{-1} = \mathrm{Stab}_{B_q}(z_w) = u T u^{-1}$ (where $u \in U_q$ is the unique element with $u(0) = z_w$); similarly $T_{w^{-1}}$ is a conjugate of $T$ in $B_q$. By Proposition 2.1 of `top_journal_theory_report.md`, for any distinct cosets $C_z = g_z B_q \neq C_{z'} = g_{z'} B_q$ and any vertex $x \in C_z$, the local bridge displacement set $x^{-1} E_w(C_z \to C_{z'})$ is a left coset of $T_w$ in $B_q$ of cardinality $k$.

- **Proof of Case A:** Fix any cyclic ordering $(C_{z_0}, C_{z_1}, \dots, C_{z_q})$ of $\mathbb{P}^1(\mathbb{F}_q)$. Pick $v_0 \in E_w(C_{z_0} \to C_{z_1})$ arbitrarily and set $u_1 := v_0 w \in C_{z_1}$. Inductively for $i = 1, \dots, q - 1$, $O_i := u_i^{-1} E_w(C_{z_i} \to C_{z_{i+1}})$ is a left coset of $T_w$, so by hypothesis $|R \cap O_i| \ge \lfloor k/2 \rfloor + 1 \ge 2 \ge 1$. Pick any $v_i \in E_w(C_{z_i} \to C_{z_{i+1}})$ with $u_i^{-1} v_i \in R$ (automatic $v_i \neq u_i$ since $1 \notin R$) and set $u_{i+1} := v_i w \in C_{z_{i+1}}$.

  At the closing step $i = q$, set $E := E_w(C_{z_q} \to C_{z_0})$ ($|E| = k$) and define
  $$A := \{\, v_q \in E : u_q^{-1} v_q \in R \,\}, \qquad B := \{\, v_q \in E : (v_q w)^{-1} v_0 \in R \,\}.$$
  Under the bijection $v_q \mapsto u_q^{-1} v_q$, $E$ maps onto a left coset $O_1 = b_1 T_w$, so $|A| = |R \cap O_1| \ge \lfloor k/2 \rfloor + 1$. For $B$, because $R = R^{-1}$, $(v_q w)^{-1} v_0 \in R \iff v_0^{-1}(v_q w) \in R$. As $v_q$ ranges over $E = E_w(C_{z_q} \to C_{z_0})$, $u_0 := v_q w$ bijects onto $E_{w^{-1}}(C_{z_0} \to C_{z_q}) = \{u_0 \in C_{z_0} : u_0 w^{-1} \in C_{z_q}\}$. Applying Proposition 2.1 to $w^{-1} \in \mathrm{PSL}(2, q) \setminus B_q$, the map $v_q \mapsto v_0^{-1}(v_q w)$ bijects $E$ onto a left coset $O_2 = b_2 T_{w^{-1}}$ of $T_{w^{-1}}$ in $B_q$. Thus $|B| = |R \cap O_2| \ge \lfloor k/2 \rfloor + 1$. By the Pigeonhole Principle,
  $$|A| + |B| \;\ge\; 2\left(\left\lfloor \frac{k}{2} \right\rfloor + 1\right) \;>\; k \;=\; |E| \implies A \cap B \neq \emptyset.$$
  Choosing any $v_q \in A \cap B$ and setting $u_0 := v_q w \in C_{z_0}$ guarantees $u_i^{-1} v_i \in R$ for **every** $i = 0, 1, \dots, q$. Concatenating the resulting Hamiltonian paths $P_i : u_i \to v_i$ in $C_{z_i}$ via the $w$-bridges $(v_i, u_{i+1})$ produces a 1-pass Hamiltonian cycle of $\mathrm{Cay}(\mathrm{PSL}(2, q), S)$.

- **Proof of Case B ($q \equiv 1 \pmod 4$, $k$ even):** Fix the universal parity-compatible ordering $(C_{z_0}, C_{z_1}, \dots, C_{z_q})$ from Theorem 2.3(3) of `top_journal_theory_report.md`, with fiber $2$-coloring $c(g_z h) = \chi(h) \in \{\pm 1\}$. By Theorem 2.3(2), $|E_w(C_{z_i} \to C_{z_{i+1}}) \cap c^{-1}(\sigma)| = k/2 \ge 2$ for each $\sigma \in \{\pm 1\}$. Pick $v_0 \in E_w(C_{z_0} \to C_{z_1})$ with $c(v_0) = +1$ and set $u_1 := v_0 w$. Inductively for $i = 1, \dots, q - 1$, let $E_i^{\mathrm{opp}} := \{v_i \in E_w(C_{z_i} \to C_{z_{i+1}}) : c(v_i) = -c(u_i)\}$. Writing $u_i = g_{z_i} h_u$ and $v_i = g_{z_i} h_v$, we have $\chi(u_i^{-1} v_i) = \chi(h_u^{-1} h_v) = c(u_i) c(v_i) = -1$; hence $v_i \mapsto u_i^{-1} v_i$ bijects $E_i^{\mathrm{opp}}$ onto $O_i^- = \{h \in O_i : \chi(h) = -1\}$. By hypothesis, $|R \cap O_i^-| \ge \lfloor k/4 \rfloor + 1 \ge 1$, so we pick $v_i \in E_i^{\mathrm{opp}}$ with $u_i^{-1} v_i \in R$ and set $u_{i+1} := v_i w$.

  At the closing step $i = q$, set $E^{\mathrm{opp}} := \{v_q \in E_w(C_{z_q} \to C_{z_0}) : c(v_q) = -c(u_q)\}$, which has exact size $k/2$. For **every** $v_q \in E^{\mathrm{opp}}$, Theorem 2.3(1),(3) and the parity-closure identity (`lemma3b_bipartite_parity_closure` in `lean/LovaszLifting.lean`) force $u_0 := v_q w \in C_{z_0}$ to satisfy
  $$c(u_0) \;=\; (-1)^q \left(\prod_{i=0}^{q} \varepsilon_w(C_{z_i} \to C_{z_{(i+1)\bmod(q+1)}})\right) c(v_0) \;=\; (-1)(+1)\, c(v_0) \;=\; -c(v_0),$$
  so $\chi(v_0^{-1}(v_q w)) = c(v_0) c(u_0) = -1$ automatically. Consequently:
  1. $v_q \mapsto u_q^{-1} v_q$ maps $E^{\mathrm{opp}}$ bijectively onto $O_1^-$ (where $O_1 = u_q^{-1} E_w(C_{z_q} \to C_{z_0}) = b_1 T_w$), giving $|A \cap E^{\mathrm{opp}}| = |R \cap O_1^-| \ge \lfloor k/4 \rfloor + 1$.
  2. $v_q \mapsto v_0^{-1}(v_q w)$ maps $E^{\mathrm{opp}}$ injectively into $O_2^-$ (where $O_2 = v_0^{-1} E_{w^{-1}}(C_{z_0} \to C_{z_q}) = b_2 T_{w^{-1}}$), and since $|E^{\mathrm{opp}}| = k/2 = |O_2^-|$, it is a bijection, giving $|B \cap E^{\mathrm{opp}}| = |R \cap O_2^-| \ge \lfloor k/4 \rfloor + 1$.

  By the Pigeonhole Principle on $E^{\mathrm{opp}}$,
  $$|A \cap E^{\mathrm{opp}}| + |B \cap E^{\mathrm{opp}}| \;\ge\; 2\left(\left\lfloor \frac{k}{4} \right\rfloor + 1\right) \;>\; \frac{k}{2} \;=\; |E^{\mathrm{opp}}| \implies A \cap B \cap E^{\mathrm{opp}} \neq \emptyset.$$
  Picking any $v_q \in A \cap B \cap E^{\mathrm{opp}}$ and setting $u_0 := v_q w$ completes the 1-pass Borel coset-lifted Hamiltonian cycle. $\blacksquare$

### Corollary 2.1a (Coset-Transversal Criterion — Avoiding the Identity Coset $U_q$ Completely)
*Every conjugate torus $T' = u T u^{-1}$ satisfies $T' \cap U_q = \{1\}$ and $|T'| = k = |B_q / U_q|$, so every left coset $O = b T'$ is a transversal of $B_q / U_q$ (containing **exactly one** element in each $U_q$-coset $\pi^{-1}(j) = \mathbb{F}_q \times \{j\}$, $j \in \mathbb{Z}_k$). Therefore:*
1. *(Non-bipartite)* *If there exists $J \subseteq \mathbb{Z}_k \setminus \{0\}$ with $|J| \ge \lfloor k/2 \rfloor + 1$ such that $\pi^{-1}(J) \subseteq R(B_q, S_B)$, then Lemma 2.1 Case A holds unconditionally.*
2. *(Bipartite, $q \equiv 1 \pmod 4$)* *If there exists $J^- \subseteq \{j \in \mathbb{Z}_k : j \text{ odd}\}$ with $|J^-| \ge \lfloor k/4 \rfloor + 1$ such that $\pi^{-1}(J^-) \subseteq R(B_q, S_B)$, then Lemma 2.1 Case B holds unconditionally.*

**Proof.** Since $\pi|_O : O \to \mathbb{Z}_k$ is a bijection and $\chi(y, j) = (-1)^j$ factors through $\pi$, $|R \cap O| \ge |J|$ in Case A and $|R \cap O^-| \ge |J^-|$ in Case B for every left coset $O = b T'$. Note that for all $q \ge 7$ ($k \ge 3$), $k - 1 \ge \lfloor k/2 \rfloor + 1$, and for all $q \equiv 1 \pmod 4$, $q \ge 9$ ($k \ge 4$ even), $k/2 \ge \lfloor k/4 \rfloor + 1$. $\blacksquare$

---

## 2. Prime-Order Borel Groups $B_p = U_p \rtimes C_{(p-1)/2}$ ($p \ge 7$ Prime)

Throughout this section, let $p \ge 7$ be a prime and $k = (p - 1)/2 \ge 3$. In $B_p = \mathbb{F}_p \times \mathbb{Z}_k$, $U_p = \mathbb{F}_p \times \{0\} \cong \mathbb{Z}_p$ has prime order $p$, and $\mathrm{Aut}(B_p)$ has exact order $p(p - 1)$, consisting of all maps $(y, j) \mapsto (\mu y + c(1 - \lambda^j),\, j)$ for $\mu \in \mathbb{F}_p^\times$, $c \in \mathbb{F}_p$.

### Proposition 2.2a (Exact Classification of All MSGS of $B_p$)
*Let $p \ge 7$ be a prime. A symmetric subset $S \subseteq B_p \setminus \{1\}$ generates $B_p$ if and only if (i) $\langle \pi(S) \rangle = C_k$, and (ii) $S$ is non-abelian ($\exists x, y \in S$ with $[x, y] \neq 1$). Consequently, every minimal symmetric generating set (MSGS) $S$ of $B_p$ is $\mathrm{Aut}(B_p)$-equivalent to **exactly one** of the following three disjoint types:*

1. **Case I ($S \cap U_p \neq \emptyset$):**
   $$S = \{(\pm 1, 0)\} \cup \bigl(\{0\} \times \bar{S}\bigr),$$
   *where $\bar{S} \subseteq \mathbb{Z}_k \setminus \{0\}$ is an MSGS of $C_k$. In particular, $\mathrm{Cay}(B_p, S)$ is **never bipartite** (as $(1, 0)$ has odd order $p$).*
2. **Subcase IIa ($S \cap U_p = \emptyset$, $\pi : S \to \mathbb{Z}_k$ not injective):**
   *$S$ **always** has rank $2$ and degree $4$, and after replacing $\lambda$ by $\mu := \lambda^r$ (with $\gcd(r, k) = 1$),*
   $$S = \{ s_1, s_1^{-1}, s_2, s_2^{-1} \}, \qquad s_1 = (0, +1),\;\; s_2 = (1, +1).$$
   *Moreover, $\mathrm{Cay}(B_p, S)$ is bipartite if and only if $k$ is even (i.e., $p \equiv 1 \pmod 4$).*
3. **Subcase IIb ($S \cap U_p = \emptyset$, $\pi : S \hookrightarrow \mathbb{Z}_k \setminus \{0\}$ injective):**
   *$S$ has rank $\ge 2$, degree $|S| = |\pi(S)| \ge 3$, is non-abelian, and $\pi(S)$ generates $C_k$. By Chen–Quimpo (1981), $\mathrm{Cay}(C_k, \pi(S))$ is always Hamiltonian-connected (if non-bipartite) or Hamiltonian-laceable (if bipartite).*

**Proof.** Because $B_p$ is a Frobenius group with Frobenius kernel $U_p$ of prime order $p$, every subgroup $H \le B_p$ either contains $U_p$ (so $H = U_p \rtimes \pi(H)$) or satisfies $H \cap U_p = \{1\}$ (so $H$ lies in a unique conjugate torus $T_c = u_c T u_c^{-1}$ and is abelian). If $\langle \pi(S) \rangle = C_k$ and $\exists x, y \in S$ with $[x, y] \neq 1$, then $1 \neq [x, y] \in [B_p, B_p] = U_p$, so $\langle [x, y] \rangle = U_p \le \langle S \rangle$, giving $\langle S \rangle = B_p$.

- **Case I:** Pick an atomic pair $\{u, u^{-1}\} \subseteq S \cap U_p$. Since $\langle u \rangle = U_p$, minimality forces $S \cap U_p = \{u, u^{-1}\}$ and requires $S' := S \setminus \{u, u^{-1}\}$ to be abelian (else $\langle S' \rangle = B_p$). Hence $S' \subseteq T_c$ for a unique conjugate torus $T_c$, and applying the automorphism $(y, j) \mapsto (\mu(y - c(1 - \lambda^j)), j)$ sends $S'$ into $T = \{0\} \times \mathbb{Z}_k$ and $u$ to $(1, 0)$. Minimality of $S$ forces $\bar{S} = \pi(S')$ to be an MSGS of $C_k$.
- **Subcase IIa:** Suppose $S \cap U_p = \emptyset$ and two distinct atomic pairs $p(s_1) \neq p(s_2) \subseteq S$ satisfy $\pi(s_1) = \pi(s_2) = r \neq 0$. Then $s_1 s_2^{-1} \in U_p \setminus \{1\}$, so $s_1$ and $s_2$ lie in **distinct** conjugate tori $T_1 \neq T_2$ (with $T_1 \cap T_2 = \{1\}$). Suppose for contradiction that $S$ contained a third atomic pair $p(t) \subseteq S \setminus (p(s_1) \cup p(s_2))$. Since $T_1 \cap T_2 = \{1\}$, $t$ cannot lie in both $T_1$ and $T_2$; without loss of generality $t \notin T_1$. Then $[s_1, t] \neq 1$, while $\pi(S \setminus p(s_2)) = \pi(S)$ still generates $C_k$, so $\langle S \setminus p(s_2) \rangle = B_p$, contradicting minimality of $S$. Hence $S = p(s_1) \cup p(s_2)$ has rank $2$, $\langle r \rangle = C_k$ (so $\gcd(r, k) = 1$ and $r \neq k/2$ since $k \ge 3$, giving degree $4$), and $\mathrm{Aut}(B_p)$ normalizes $s_1 = (0, r)$ and $s_2 = (1, r)$. Relabeling $C_k$ by $\mu = \lambda^r$ gives $s_1 = (0, +1)$ and $s_2 = (1, +1)$.
- **Subcase IIb:** Since $S$ is non-abelian, $S$ has at least $2$ distinct atomic pairs. Because $\pi$ is injective on $S$ and $C_k$ contains at most one involution ($k/2$ when $k$ is even), at least one atomic pair in $S$ has size $2$, so $|S| = |\pi(S)| \ge 2 + 1 = 3$. $\blacksquare$

---

### Theorem 2.2b (100% Unconditional Case I Path Theorem — ALL Primes $p \ge 7$)
*Let $p \ge 7$ be **any** prime, $k = (p - 1)/2 \ge 3$, and let $S_B \subseteq B_p \setminus \{1\}$ be **any** symmetric generating set of $B_p$ with $S_B \cap U_p \neq \emptyset$ (equivalently, $S_B$ contains at least one element of order $p$). Then $\mathrm{Cay}(B_p, S_B)$ satisfies Corollary 2.1a(1) (at least $\lfloor k/2 \rfloor + 1$ non-trivial $U_p$-cosets are completely reachable from $1$ via explicit deterministic Hamiltonian paths). Consequently, for **every** prime $p \ge 7$ and **every** symmetric generating set $S$ of $\mathrm{PSL}(2, p)$ such that $\langle S \cap B_p \rangle = B_p$ and $S \cap U_p \neq \emptyset$, $\mathrm{Cay}(\mathrm{PSL}(2, p), S)$ unconditionally admits a deterministic 1-pass Borel coset-lifted Hamiltonian cycle.*

The proof is completely self-contained and proceeds through two elementary explicit-path lemmas and Cauchy–Davenport. By passing to a minimal symmetric generating subset $S_0 \subseteq S_B$ containing a chosen element of $S_B \cap U_p$ and applying Proposition 2.2a(1), we work in normalized coordinates $S_0 = \{(\pm 1, 0)\} \cup (\{0\} \times \bar{S})$, where $\bar{S}$ is an MSGS of $C_k$. In $\mathrm{Cay}(B_p, S_0)$, each column $C_j := \mathbb{F}_p \times \{j\}$ ($j \in \mathbb{Z}_k$) is a $p$-cycle with vertical step $\delta_j := \lambda^j \in (\mathbb{F}_p^\times)^2$ (pairwise distinct across $j \in \mathbb{Z}_k$), and for every $r \in \bar{S}$, columns $C_j$ and $C_{j+r}$ are linked by the identity horizontal matching $(y, j) \leftrightarrow (y, j + r)$ ($y \in \mathbb{F}_p$).

#### Lemma 2.2b(i) (Two-Column 8-Shift Lemma)
*Let $p \ge 7$ be prime, and let $C_A, C_B$ be two vertex-disjoint $p$-cycles on $\mathbb{F}_p \times \{A\}$ (step $\pm a$) and $\mathbb{F}_p \times \{B\}$ (step $\pm b$) with $a, b \in \mathbb{F}_p^\times$, $a \neq b$, joined by the identity matching $(y, A) \leftrightarrow (y, B)$ ($y \in \mathbb{F}_p$). Let $D(a, b) \subseteq \mathbb{F}_p$ be the set of shifts $s \in \mathbb{F}_p$ such that $C_A \cup C_B$ admits a Hamiltonian path from $(y_0, A)$ to $(y_0 + s, B)$ (independent of $y_0$ by translation).*
1. *If $b \equiv -a \pmod p$ ($C_A \cup C_B \cong C_p \square K_2$, the odd prism), then $D(a, -a) = \mathbb{F}_p$ ($|D(a, -a)| = p \ge 7$).*
2. *If $b \not\equiv \pm a \pmod p$, then*
   $$D(a, b) \;\supseteq\; D_2(a, b) := \bigl\{\, \pm a \pm b,\;\; \pm 2a,\;\; \pm 2b,\;\; \pm 2a \pm 2b \,\bigr\} \pmod p,$$
   *and $|D_2(a, b)| \ge 8$ for every prime $p \ge 11$ (and $|D_2(a, b)| \ge 6$ for $p = 7$).*

**Proof.** Without loss of generality set $y_0 = 0$.

1. **Odd-prism snake ($b \equiv -a \pmod p$):** Note that step $-a$ generates the same $p$-cycle adjacency as $+a$. Let $x^* := s a^{-1} \bmod p \in \{0, \dots, p-1\}$.
   - If $x^* = 0$: traverse $(0, A) \to (a, A) \to \dots \to ((p-1)a, A) \to ((p-1)a, B) \to \dots \to (0, B)$.
   - If $x^* = 2m$ is even ($1 \le m \le (p-1)/2$): perform $m$ alternating rungs $(2i a, A) \to (2i a, B) \to ((2i+1)a, B) \to ((2i+1)a, A)$ for $i = 0, \dots, m - 1$ (visiting $\{0, \dots, 2m-1\}a$ in both columns and ending at $((2m-1)a, A)$), then walk $+a$ on $A$ through $(2m a, A), \dots, ((p-1)a, A)$, cross to $((p-1)a, B)$, and walk $-a$ on $B$ to $(2m a, B) = (s, B)$.
   - If $x^*$ is odd: replace $a$ by $-a$; then $s (-a)^{-1} \equiv p - x^* \pmod p$ is even, and the even construction applies verbatim.

2. **General case ($b \not\equiv \pm a \pmod p$):** We exhibit explicit deterministic Hamiltonian paths from $(0, A)$ to $(s, B)$ for all four families in $D_2(a, b)$:
   - **Type 1 (1-pass, shifts $\epsilon_1 a + \epsilon_2 b$, $\epsilon_1, \epsilon_2 \in \{\pm 1\}$):** Walk $-\epsilon_1 a$ for $p - 1$ steps in $C_A$ from $(0, A)$ to $(\epsilon_1 a, A)$, cross to $(\epsilon_1 a, B)$, and walk $-\epsilon_2 b$ for $p - 1$ steps in $C_B$, ending at $(\epsilon_1 a + \epsilon_2 b, B)$.
   - **Type 2 (2-pass, shifts $-2a'$ for $a' \in \{\pm a\}$):** Fix $b' = b$ (so $b' \neq \pm a'$), and let $t \in \{0, 1, \dots, p - 1\}$ be the unique residue satisfying $(t + 2) a' \equiv b' \pmod p$. Because $b' \neq a'$, $t \neq p - 1$, so $0 \le t \le p - 2$. Define $u := t a'$, $v := -a'$, and $w := (t + 1)a' \equiv v + b' \pmod p$.
     * Step 1: Walk $+a'$ for $t$ steps in $C_A$: $(0, A) \to (a', A) \to \dots \to (u, A)$.
     * Step 2: Cross to $(u, B)$ and walk $+b'$ in $C_B$ until hitting $(v, B)$. (Since $t \neq p - 1$, $u \neq v$; since $w = v + b'$ is the immediate successor of $v$ in direction $+b'$ and $w - u = a' \neq 0$, this arc terminates at $v$ strictly before reaching $w$, leaving $w$ unvisited in $C_B$.)
     * Step 3: Cross to $(v, A) = (-a', A)$ and walk $-a'$ for $p - 2 - t \ge 0$ steps to $(w, A) = ((t+1)a', A)$, visiting every remaining vertex of $C_A$.
     * Step 4: Cross to $(w, B) = (v + b', B)$ and walk $+b'$ through all remaining vertices of $C_B$, terminating at $(u - b', B)$.
     The endpoint is $u - b' = t a' - b' = (b' - 2a') - b' = -2a'$.
   - **Type 3 (Reversed 2-pass, shifts $\pm 2b$):** Apply Type 2 with $(C_A, a) \leftrightarrow (C_B, b)$ to obtain a Hamiltonian path from $(0, B)$ to $(\mp 2b, A)$, reverse the path, and translate all $\mathbb{F}_p$-coordinates by $\pm 2b$; the result is a Hamiltonian path from $(0, A)$ to $(\pm 2b, B)$.
   - **Type 4 (Forward-return 2-pass, shifts $-2a' - 2b'$ for all $a' \in \{\pm a\}$, $b' \in \{\pm b\}$):** Let $t \in \{0, \dots, p - 1\}$ be the unique residue satisfying $(t + 2)a' \equiv -b' \pmod p$. Because $b' \neq -a'$, $t \neq p - 1$, so $0 \le t \le p - 2$. Define $u := t a'$, $v := (t + 1)a'$, and $w := -a'$. Observe that $v + b' = (t + 1)a' + b' = (-a' - b') + b' = -a' = w$, while $u - w = (t + 1)a' = -a' - b' \neq 0$ (as $b' \neq -a'$) and $u \neq v$ (as $a' \neq 0$).
     * Step 1: Walk $+a'$ for $t$ steps in $C_A$ from $(0, A)$ to $(u, A)$.
     * Step 2: Cross to $(u, B)$ and walk $+b'$ in $C_B$ until hitting $(v, B)$. (Because $w = v + b' \neq u$, this arc stops immediately before $w$, leaving $w$ unvisited in $C_B$.)
     * Step 3: Cross to $(v, A) = ((t+1)a', A)$ and walk $+a'$ for $p - 2 - t \ge 0$ steps to $(w, A) = (-a', A)$, visiting every remaining vertex of $C_A$.
     * Step 4: Cross to $(w, B) = (v + b', B)$ and walk $+b'$ through all remaining vertices of $C_B$, terminating at $(u - b', B)$.
     The endpoint is $u - b' = t a' - b' = (-2a' - b') - b' = -2a' - 2b'$.

   **Cardinality lower bound ($|D_2(a, b)| \ge 8$ for $p \ge 11$, $\ge 6$ for $p = 7$):** Set $r := b a^{-1} \in \mathbb{F}_p^\times \setminus \{+1, -1\}$, so $a^{-1} D_2(a, b) = \{\pm(r+1), \pm(r-1), \pm 2, \pm 2r, \pm 2(r+1), \pm 2(r-1)\}$.
   - The four elements $\{r + 1, r - 1, -r + 1, -r - 1\}$ are pairwise distinct (any equality forces $2 = 0$, $2r = 0$, or $r = \pm 1$, all impossible).
   - The four elements $\{2, -2, 2r, -2r\}$ are pairwise distinct (as $p \ge 7$ and $r \neq \pm 1$).
   - If $r \notin \{\pm 3, \pm 3^{-1}\}$: checking all equations $\pm 2 = \pm r \pm 1$ yields only $r \in \{\pm 1, \pm 3\}$, and $\pm 2r = \pm r \pm 1$ yields only $r \in \{\pm 1, \pm 3^{-1}\}$. Thus $\{\pm(r+1), \pm(r-1), \pm 2, \pm 2r\}$ already consists of **8 pairwise distinct elements** of $\mathbb{F}_p$ (for all $p \ge 7$).
   - If $r = \pm 3$: then $a^{-1} D_2(a, b)$ contains $\{\pm 2, \pm 4, \pm 6, \pm 8\}$. Two elements of $\{\pm 2, \pm 4, \pm 6, \pm 8\}$ coincide mod $p$ only if $p \mid 2m$ for some $1 \le m \le 8$, which for odd prime $p$ requires $p \le 7$. Hence $|D_2(a, b)| \ge 8$ for every prime $p \ge 11$, while for $p = 7$, $\{\pm 2, \pm 4, \pm 6\} \bmod 7 = \{1, 2, 3, 4, 5, 6\}$ has size $6$.
   - If $r = \pm 3^{-1}$: multiplying by $r^{-1} = \pm 3$ reduces symmetrically to the $r = \pm 3$ case, again giving $|D_2(a, b)| \ge 8$ for all $p \ge 11$ (and $6$ for $p = 7$). $\blacksquare$

#### Lemma 2.2b(ii) (Universal Zipper Return Lemma)
*Let $L_0, L_1, \dots, L_\ell$ ($\ell \ge 0$) be a path of $\ell + 1$ columns, where each $L_i$ is a $p$-cycle with step $\delta_i \in \mathbb{F}_p^\times$ and consecutive columns $L_i, L_{i+1}$ are joined by the identity matching $(y, L_i) \leftrightarrow (y, L_{i+1})$. Then for every $x_0 \in \mathbb{F}_p$ and every sign $\sigma \in \{+1, -1\}$, there exists an explicit deterministic Hamiltonian path of $L_0 \cup L_1 \cup \dots \cup L_\ell$ from $(x_0, L_0)$ to $(x_0 + (-1)^{\ell+1} \sigma \delta_\ell,\, L_0)$.*

**Proof.** By induction on $\ell \ge 0$.
- **Base case ($\ell = 0$):** Walk $+\sigma \delta_0$ for $p - 1$ steps along $L_0$ from $(x_0, L_0)$ to $(x_0 - \sigma \delta_0, L_0)$, achieving shift $\Delta_0 = -\sigma \delta_0 = (-1)^1 \sigma \delta_0 \neq 0$.
- **Inductive step ($\ell \ge 1$):** By induction hypothesis, for any $u \in \mathbb{F}_p$, $L_1 \cup \dots \cup L_\ell$ admits a Hamiltonian path from $(u, L_1)$ to $(u + \Delta, L_1)$ with $\Delta := (-1)^\ell \sigma \delta_\ell \in \mathbb{F}_p^\times$. Let $t \in \{0, 1, \dots, p - 1\}$ be the unique residue satisfying $(t + 1)\delta_0 \equiv -\Delta \pmod p$. Because $\Delta \not\equiv 0 \pmod p$, $t \neq p - 1$, so $0 \le t \le p - 2$.
  1. Walk $+\delta_0$ for $t$ steps in $L_0$: $(x_0, L_0) \to (x_0 + \delta_0, L_0) \to \dots \to (u, L_0)$ where $u := x_0 + t \delta_0$.
  2. Cross to $(u, L_1)$ and traverse the inductive Hamiltonian path of $L_1 \cup \dots \cup L_\ell$, ending at $(u + \Delta, L_1) = (x_0 + t\delta_0 - (t+1)\delta_0, L_1) = (x_0 - \delta_0, L_1)$.
  3. Cross back to $(x_0 - \delta_0, L_0)$ and walk $-\delta_0$ for $p - 2 - t \ge 0$ steps through $(x_0 - 2\delta_0, L_0), \dots, (x_0 + (t+1)\delta_0, L_0)$, visiting every remaining vertex of $L_0$ (including the degenerate $t = 0$ and $t = p - 2$ cases with zero exceptions).
  The final vertex is $(x_0 + (t+1)\delta_0, L_0) = (x_0 - \Delta, L_0) = (x_0 + (-1)^{\ell+1} \sigma \delta_\ell, L_0)$. $\blacksquare$

#### Completion of Proof of Theorem 2.2b (Case Ia and Case Ib)
Let $\bar{C} = (c_0 = 0, c_1, \dots, c_{k-1})$ be a Hamiltonian cycle of $\mathrm{Cay}(C_k, \bar{S})$ (which exists for every connected Cayley graph on the cyclic group $C_k$, $k \ge 3$). Recall that by the **Cauchy–Davenport Theorem**, for any non-empty subsets $A_1, \dots, A_r \subseteq \mathbb{F}_p$,
$$\left| A_1 + A_2 + \dots + A_r \right| \;\ge\; \min\!\left(p,\;\; \sum_{i=1}^{r} |A_i| - (r - 1)\right).$$

**Claim (Full-Chain Reachability):** *Whenever $\mathrm{Cay}(C_k, \bar{S})$ has a Hamiltonian path $(v_0 = 0, v_1, \dots, v_{k-1} = j^*)$ from $0$ to $j^*$, every vertex $(y^*, j^*)$ ($y^* \in \mathbb{F}_p$) is reachable from $(0, 0)$ in $\mathrm{Cay}(B_p, S_0)$.*  
*Proof of Claim.* Partition $(v_0, \dots, v_{k-1})$ into $s = \lfloor k/2 \rfloor$ disjoint pairs $(v_0, v_1), \dots, (v_{2s-2}, v_{2s-1})$, plus (if $k$ is odd) the single column $v_{k-1}$ (which yields shifts $\{\pm \delta_{v_{k-1}}\}$ of size $2$). Each pair $(v_{2i}, v_{2i+1})$ yields shifts $D(\delta_{v_{2i}}, \delta_{v_{2i+1}})$ of size $\ge 6$ (for $p \ge 7$) by Lemma 2.2b(i). By Cauchy–Davenport:
- If $k = 2s$ ($p = 4s + 1$, $s \ge 2$): $\sum |A_i| - (s - 1) \ge 6s - s + 1 = 5s + 1 > 4s + 1 = p$.
- If $k = 2s + 1$ ($p = 4s + 3$, $s \ge 1$): $\sum |A_i| - s \ge 6s + 2 - s = 5s + 2 \ge 4s + 3 = p$.
Thus the sumset equals $\mathbb{F}_p$, and concatenating the corresponding explicit block paths yields a Hamiltonian path $(0, 0) \to (y^*, j^*)$ for every $y^* \in \mathbb{F}_p$. $\square$

We now complete both subcases of Case I:

- **Subcase Ib ($\deg(\mathrm{Cay}(C_k, \bar{S})) \ge 3$):**
  By Chen–Quimpo (1981), $\mathrm{Cay}(C_k, \bar{S})$ is either Hamiltonian-connected (if non-bipartite) or Hamiltonian-laceable (if bipartite).
  - If $\mathrm{Cay}(C_k, \bar{S})$ is **non-bipartite**: every $j^* \in \mathbb{Z}_k \setminus \{0\}$ admits a Hamiltonian path from $0$ in $\mathrm{Cay}(C_k, \bar{S})$, so by the Claim all $k - 1 \ge \lfloor k/2 \rfloor + 1$ non-trivial $U_p$-cosets are completely reachable from $1$.
  - If $\mathrm{Cay}(C_k, \bar{S})$ is **bipartite** ($k$ even): every element of $\bar{S}$ must be odd in $\mathbb{Z}_k$, so for $\bar{S}$ to be an MSGS of rank $\ge 2$ ($|\bar{S}| \ge 3$), $k$ must be divisible by $2$ and at least two distinct odd primes, hence $k \ge 2 \cdot 3 \cdot 5 = 30$ and $s := k/2 \ge 15$. By the Claim and Hamiltonian-laceability of $\mathrm{Cay}(C_k, \bar{S})$, all $k/2$ odd $U_p$-cosets are already completely reachable from $1$. We need only **one** additional even coset $j^* = c_{k-2} \neq 0$ along $\bar{C}$ to reach $k/2 + 1 = \lfloor k/2 \rfloor + 1$ cosets! Traverse the forward arc $(c_0, c_1, \dots, c_{k-3})$ of $k - 2 = 2(s - 1)$ columns (paired into $s - 1$ two-column blocks, each of shift size $\ge 6$), hop horizontally into $C_{c_{k-2}}$, and finish $(C_{c_{k-2}}, C_{c_{k-1}})$ via the Zipper Return Lemma (shift set $\{\pm \delta_{c_{k-1}}\}$, size $2$). By Cauchy–Davenport, the total shift set in column $c_{k-2}$ has size at least
    $$\min\!\bigl(p,\; 6(s - 1) + 2 - (s - 1)\bigr) = \min(p,\; 5s - 3) = p$$
    since $5s - 3 \ge 4s + 1 = p \iff s \ge 4$ (and here $s \ge 15$). Thus $k/2 + 1$ cosets are completely reachable!

- **Subcase Ia ($\deg(\mathrm{Cay}(C_k, \bar{S})) = 2$, so $\mathrm{Cay}(C_k, \bar{S}) \cong C_k$ along $\bar{C} = (c_0, \dots, c_{k-1})$):**
  For any $m \in \{1, \dots, k - 1\}$, by reversing $\bar{C}$ if needed, we orient $\bar{C}$ so that $c_m$ sits at distance $M := \max(m, k - m)$ from $c_0$.
  - If $M = k - 1$ ($m \in \{1, k - 1\}$): the Claim directly gives complete reachability of $c_1$ and $c_{k-1}$.
  - If $k/2 < M \le k - 2$: traverse the forward arc of $M$ columns $(c_0, \dots, c_{M-1})$ partitioned into $\lfloor M/2 \rfloor$ pairs (each of shift size $\ge 8$ for $p \ge 11$ by Lemma 2.2b(i)) plus $(M \bmod 2)$ single column (shift size $2$), hop horizontally into $c_M$, and finish the remaining $k - M$ columns $(c_M, c_{M+1}, \dots, c_{k-1})$ via the Zipper Return Lemma (shift set $\{\pm \delta_{c_{k-1}}\}$, size $2$). The Cauchy–Davenport lower bound on the resulting shift set in column $c_M$ is
    $$L(M) := \begin{cases} 7 \cdot \frac{M}{2} + 2 & \text{if } M \text{ even}, \\ 7 \cdot \frac{M - 1}{2} + 3 & \text{if } M \text{ odd}. \end{cases}$$
  We check all primes $p \ge 7$ ($k = (p - 1)/2 \ge 3$):
  1. **$p = 7$ ($k = 3$):** Need $\lfloor 3/2 \rfloor + 1 = 2$ cosets; $m \in \{1, 2\}$ both have $M = 2 = k - 1$, covered by the Claim.
  2. **$p = 11$ ($k = 5$):** Need $\lfloor 5/2 \rfloor + 1 = 3$ cosets. Both $m = 1, 4$ have $M = 4 = k - 1$ (covered by the Claim). For $m = 2$, $M = 3$: the forward arc $(c_0, c_4, c_3)$ plus zipper $(c_2, c_1)$ gives the sumset $A + B_1 + B_2 \subseteq \mathbb{F}_{11}$, where $A = D_2(\delta_{c_0}, \delta_{c_4})$ has $|A| \ge 8$, $B_1 = \{\pm \delta_{c_3}\}$ ($|B_1| = 2$), and $B_2 = \{\pm \delta_{c_1}\}$ ($|B_2| = 2$). By Cauchy–Davenport, $|A + B_1| \ge 9$. If $|A + B_1| \ge 10$, then $|A + B_1 + B_2| \ge \min(11, 10 + 2 - 1) = 11$. Note directly that for any $Y \subseteq \mathbb{F}_p$ ($1 \le |Y| \le p - 1$) and any $2$-element set $B = \{0, d\}$ ($d \neq 0$), $|Y + B| = |Y| + 1 \iff |(Y + d) \setminus Y| = 1 \iff Y$ is a single arithmetic progression of common difference $d$ (cf. Vosper 1956). Thus if $|A + B_1| = 9$, then $X := A + B_1$ is an arithmetic progression of length $9$ with common difference $2 \delta_{c_3}$. Because its complement in $\mathbb{F}_{11}$ has size $2$, the common difference of a length-$9$ arithmetic progression in $\mathbb{F}_{11}$ is unique up to sign. Since $11 \equiv 3 \pmod 4$, $-1 \notin (\mathbb{F}_{11}^\times)^2$, so $\delta_{c_1} \neq \pm \delta_{c_3} \implies 2\delta_{c_1} \neq \pm 2\delta_{c_3}$. Thus $X$ is not an arithmetic progression of step $2\delta_{c_1}$, forcing $|X + B_2| \ge 9 + 2 = 11 = p$. Hence $c_2$ is also completely reachable, giving $3$ cosets!
  3. **All primes $p \ge 13$ ($k \ge 6$):** For any integer $M$ with $k/2 < M \le k - 1$, the set $\{m \in \{1, \dots, k-1\} : \max(m, k - m) \ge M\} = \{1, \dots, k - M\} \cup \{M, \dots, k - 1\}$ has exact cardinality $2(k - M)$. Write $k = 4q + r_0$ ($r_0 \in \{0, 1, 2, 3\}$), so $p = 8q + 2r_0 + 1$:
     - **$k = 4q$ ($q \ge 2$, $p = 8q + 1$):** Set $M = 3q - 1 > 2q$. Then $2(k - M) = 2q + 2 > \lfloor k/2 \rfloor + 1 = 2q + 1$.
       * $q$ odd ($M$ even): $L(M) = \frac{7(3q-1)}{2} + 2 = \frac{21q - 3}{2} \ge 8q + 1 \iff 5q \ge 5$ (holds for $q \ge 1$).
       * $q$ even ($M$ odd): $L(M) = \frac{7(3q-2)}{2} + 3 = \frac{21q - 8}{2} \ge 8q + 1 \iff 5q \ge 10$ (holds for $q \ge 2$).
     - **$k = 4q + 1$ ($q \ge 2$, $p = 8q + 3$):** Set $M = 3q > 2q + \frac{1}{2}$. Then $2(k - M) = 2q + 2 > 2q + 1$.
       * $q$ even ($M$ even): $L(M) = \frac{21q}{2} + 2 \ge 8q + 3 \iff 5q \ge 2$ (holds for $q \ge 2$).
       * $q$ odd ($M$ odd): $L(M) = \frac{21q - 1}{2} \ge 8q + 3 \iff 5q \ge 7$ (holds for $q \ge 2$).
     - **$k = 4q + 2$ ($q \ge 1$, $p = 8q + 5$):** Set $M = 3q + 1 > 2q + 1$. Then $2(k - M) = 2q + 2 = \lfloor k/2 \rfloor + 1$.
       * $q$ odd ($M$ even): $L(M) = \frac{21q + 11}{2} \ge 8q + 5 \iff 5q + 1 \ge 0$ (holds for $q \ge 1$).
       * $q$ even ($M$ odd): $L(M) = \frac{21q}{2} + 3 \ge 8q + 5 \iff 5q \ge 4$ (holds for $q \ge 1$).
     - **$k = 4q + 3$ ($q \ge 1$, $p = 8q + 7$):** Set $M = 3q + 2 > 2q + \frac{3}{2}$. Then $2(k - M) = 2q + 2 = \lfloor k/2 \rfloor + 1$.
       * $q$ even ($M$ even): $L(M) = \frac{21q + 18}{2} \ge 8q + 7$ (holds for $q \ge 1$).
       * $q$ odd ($M$ odd): $L(M) = \frac{21q + 13}{2} \ge 8q + 7 \iff 5q \ge 1$ (holds for $q \ge 1$).

In every case, at least $\lfloor k/2 \rfloor + 1$ non-trivial $U_p$-cosets are completely reachable from $1$. Applying Corollary 2.1a(1) and Lemma 2.1 completes the proof. $\blacksquare$

*(Machine verification in `theory/borel_prime_proof_verify.js`: Constructor A implements this exact deterministic algorithm with zero randomness and verified **100% of all $k - 1$ non-trivial cosets** across every Case I orbit of $B_7, B_{11}, B_{13}, B_{17}, B_{19}$ (926 paths) plus stress tests on $B_{23}$ (order 253, 10/10 cosets, 230/230 paths) and $B_{29}$ (order 406, 13/13 cosets, 377/377 paths) — **1,533** deterministic paths verified, 0 failures.)*

---

### Proposition 2.2c (Subcase IIa & Subcase IIb: Partial Unconditional Results, Cycle-Hopping Structure, and Exact Open Boundaries)

#### 1. Subcase IIa ($S_B = \{s_1^{\pm 1}, s_2^{\pm 1}\}$, $s_1 = (0, +1)$, $s_2 = (1, +1)$)

- **Theorem (Deterministic $2p$-Cycle Subset-Sum Theorem for Even $k$, $p \equiv 1 \pmod 4$):**
  *For every prime $p \equiv 1 \pmod 4$ ($p \ge 13$, $k = (p - 1)/2 \ge 6$ even) and every Subcase IIa generating set $S_B = \{s_1^{\pm 1}, s_2^{\pm 1}\}$ of $B_p$, **both** odd cosets $\pi^{-1}(1)$ and $\pi^{-1}(k - 1)$ are 100% completely reachable from $(0, 0)$ via explicit deterministic Hamiltonian paths. In particular, for $p = 13$ ($\lfloor 6/4 \rfloor + 1 = 2$), Subcase IIa satisfies Lemma 2.1 unconditionally.*

  **Proof.** For each $j \in \mathbb{Z}_k$, the edges $s_1, s_2$ between column $C_j$ and column $C_{j+1}$ form a single alternating $2p$-cycle $Z_{j, j+1}$:
  $$(y, j) \xrightarrow{s_1} (y, j+1) \xrightarrow{s_2^{-1}} (y - \mu^j, j) \xrightarrow{s_1} (y - \mu^j, j+1) \to \dots$$
  Because $k$ is even, $B_p$ partitions into $k/2$ vertex-disjoint $2p$-cycles $Z_{0, 1}, Z_{2, 3}, \dots, Z_{k-2, k-1}$. Entering $Z_{2i, 2i+1}$ at $(y, 2i)$, traversing $Z_{2i, 2i+1}$ in the two opposite directions exits in column $2i + 1$ at either $(y, 2i + 1)$ (shift $0$) or $(y + \mu^{2i}, 2i + 1)$ (shift $+\mu^{2i}$). Crossing from column $2i + 1$ to column $2i + 2$ via $s_1$ or $s_2$ adds either $0$ or $+\mu^{2i+1}$. Concatenating all $k/2$ blocks yields a Hamiltonian path from $(0, 0)$ to $(y^*, k - 1)$ for **every** $y^*$ in the subset-sum set
  $$\Sigma(A) := \left\{ \sum_{a \in I} a : I \subseteq A \right\} \subseteq \mathbb{F}_p, \qquad A := \{1, \mu, \mu^2, \dots, \mu^{k-2}\}.$$
  Because $|A| = k - 1 = (p - 3)/2$ consists of pairwise distinct elements of $\mathbb{F}_p$, the **Dias da Silva–Hamidoune Theorem (1994)** on restricted $r$-fold sumsets gives
  $$|\Sigma(A)| \;\ge\; \left|\lfloor (k-1)/2 \rfloor^\wedge A\right| \;\ge\; \min\!\left(p,\;\; \left\lfloor \frac{(k-1)^2}{4} \right\rfloor + 1\right).$$
  For every prime $p \ge 23$ ($k - 1 \ge 10$), $\lfloor (k-1)^2/4 \rfloor + 1 \ge \lfloor 100/4 \rfloor + 1 = 26 > 23$ (and inductively $\frac{m^2}{4} + 1 \ge 2m + 3$ for all $m \ge 10$), so $\Sigma(A) = \mathbb{F}_p$. For $p \in \{13, 17\}$, direct evaluation confirms $\Sigma(A) = \mathbb{F}_p$ for every primitive generator $\mu$ of $(\mathbb{F}_p^\times)^2$ (verified explicitly in Constructor B of `theory/borel_prime_proof_verify.js` for $p = 13, 17, 29, 37$). Symmetrically, re-pairing $B_p = Z_{k-1, 0} \sqcup Z_{k-3, k-2} \sqcup \dots \sqcup Z_{1, 2}$ and traversing leftward achieves every $(y^*, 1)$ with $y^* \in \Sigma(\{-\mu^{k-1}, \dots, -\mu\}) = -\mu \Sigma(A) = \mathbb{F}_p$. $\blacksquare$

- **Structural Lemma (Cycle-Hopping & Disjoint-Torus Involution Symmetry):**
  Partitioning $B_p$ into the $p$ horizontal $k$-cycles $C(y) = \{(y, 0), \dots, (y, k-1)\}$ generated by $s_1 = (0, +1)$, traversing $C(y)$ in one unbroken pass from $(y, c)$ and exiting via $s_2^{\pm 1}$ defines a 4-regular transition system on $\mathbb{F}_p \times \mathbb{Z}_k$:
  $$(y, c) \;\longmapsto\; \begin{cases} (y + \mu^{c-1},\; c) \text{ or } (y - \mu^{c-2},\; c - 2) & (\text{walking }+1 \text{ around } C(y)), \\ (y - \mu^c,\; c) \text{ or } (y + \mu^{c+1},\; c + 2) & (\text{walking }-1 \text{ around } C(y)). \end{cases}$$
  Any $p$-vertex path visiting all $y \in \mathbb{F}_p$ in this system lifts to a Hamiltonian path of $\mathrm{Cay}(B_p, S_B)$ reaching $(y^*, c^* \pm 1)$ for $y^* \neq 0$ (i.e., outside $T_0 = \langle s_1 \rangle$). Moreover, the exact involution automorphism $\tau \in \mathrm{Aut}(B_p)$ defined by $\tau(y, \alpha) = (-y + (1 - \alpha)/(1 - \mu),\, \alpha)$ satisfies $\tau(s_1) = s_2$, $\tau(s_2) = s_1$, and $\tau(T_0) = T_1 = \langle s_2 \rangle$. Because $T_0 \cap T_1 = \{1\}$, combining $T_0$-cycle-hopping with its $\tau$-image covers **100% of every coset** (including $y^* = 0$) whenever $T_0$-cycle-hopping covers all $y^* \neq 0$.

#### 2. Subcase IIb ($S_B \cap U_p = \emptyset$, $\pi|_{S_B}$ Injective) — Algebraic Obstruction for Cubic Cycle-Hopping

- **Proposition (Algebraic Impossibility of Pure $T_0$-Cycle-Hopping in Cubic Subcase IIb):**
  *Suppose $S_B = \{s_1^{\pm 1}, t\}$ is cubic ($|S_B| = 3$, requiring $k$ even, i.e. $p \equiv 1 \pmod 4$) with $s_1 = (0, +1)$ and involution $t = (1, k/2)$ (e.g., $B_{13}$ Orbit #2 `(6,2)` bipartite, and $B_{17}$ Orbits #3, #7 `(8,2)` non-bipartite). Because $\mu^{k/2} = -1$, every unbroken $T_0$-cycle-hop from $(y, c)$ to $(y', c')$ with $c' = c \pm 1 + k/2$ satisfies*
  $$y' \;=\; y + \mu^{c \pm 1} \;=\; y - \mu^{c'}$$
  *depending **solely** on the destination column $c'$. In particular, for $B_{13}$ ($k = 6$), any cyclic sequence $c \in \{0, 2, 4\}$ satisfies $\mu^0 + \mu^2 + \mu^4 = 0 \pmod{13}$, obstructing any $p$-step visit of $\mathbb{F}_{13}$; empirically pure $T_0$-cycle-hopping reaches $0/39$ targets in $B_{13}$ `(6,2)` and $0/119$ targets in $B_{17}$ `(8,2)`. Thus any general proof for cubic Subcase IIb must genuinely split the $T_0$-cycles $C(y)$.*

#### 3. Honest Open Boundaries for Prime $p \ge 7$
While exhaustive computation confirms **100% full HC/HL (34 / 34 orbits, 2,864 verified paths, zero exceptions)** across $B_7, B_{11}, B_{13}, B_{17}, B_{19}$, a uniform all-primes algebraic proof of Lemma 2.1 remains open in the following exact regimes:
1. **Subcase IIa** for odd $k$ ($p \equiv 3 \pmod 4$, $p \ge 11$) and for even $k \ge 8$ ($p \equiv 1 \pmod 4$, $p \ge 17$, where $\lfloor k/4 \rfloor + 1 \ge 3$ requires at least one middle odd coset beyond $\{1, k-1\}$).
2. **Subcase IIb** in general (both degree-4 orbits where Cycle-Hopping empirically reaches 100% of $y^* \neq 0$ but lacks a general all-$p$ proof, and cubic / non-$C_k$-generator composite-$k$ orbits such as $B_{13}$ `(6,2)` and `(3,2)`).

---

## 3. Extension to Prime Powers $q = p^f \ge 7$ ($B_8, B_9, B_{16}, B_{25}$)

### Theorem 3.1 (100% Unconditional Fiber Theorem for ALL Prime Powers $q = p^f \ge 7$ When $\langle S_B \cap U_q \rangle = U_q$)
*Let $q = p^f \ge 7$ be **any** prime power ($f \ge 2$, $k = (q - 1)/d \ge 4$), and let $S_B = S_B^{-1}$ be any symmetric generating set of $B_q$ such that $S_U := S_B \cap U_q$ generates the full unipotent radical $U_q \cong (\mathbb{F}_q, +) \cong \mathbb{Z}_p^f$. Then **every** non-trivial $U_q$-coset $\pi^{-1}(j^*)$ ($j^* \in \mathbb{Z}_k \setminus \{0\}$) is 100% reachable from $1$ in $\mathrm{Cay}(B_q, S_B)$. Consequently, by Corollary 2.1a(1) and Lemma 2.1, for **every** prime power $q = p^f \ge 7$ and **every** symmetric generating set $S$ of $\mathrm{PSL}(2, q)$ with $\langle S \cap B_q \rangle = B_q$ and $\langle S \cap U_q \rangle = U_q$, $\mathrm{Cay}(\mathrm{PSL}(2, q), S)$ unconditionally admits a deterministic 1-pass Borel coset-lifted Hamiltonian cycle.*

**Proof.** Note first that $\mathrm{Cay}(B_q, S_B)$ is **non-bipartite** (for odd $p$, every element of $S_U$ has odd order $p$; for $p = 2$, $|B_q^{\mathrm{ab}}| = 2^f - 1$ is odd by Proposition 2.2 of `top_journal_theory_report.md`). Let $\bar{S} := \pi(S_B) \setminus \{0\}$ generate $C_k$, and fix a Hamiltonian cycle $\bar{C} = (c_0 = 0, c_1, \dots, c_{k-1})$ of $\mathrm{Cay}(C_k, \bar{S})$. By conjugation in $B_q$, we may assume one generator of $S_B \setminus U_q$ lies in $T$, or more simply work directly in the coset partition $C_i := U_q g_i$ along $\bar{C}$ (choosing one lift $s_i \in S_B$ for each cycle edge $c_i \to c_{i+1}$, which gives a bijection matching $C_i \leftrightarrow C_{i+1}$!). Without loss of generality (replacing $S_B$ by a subset containing $S_U$ and one lift per edge of $\bar{C}$), every column $C_i = \mathbb{F}_q \times \{c_i\}$ is a Cayley graph on the abelian group $U_q \cong \mathbb{Z}_p^f$ of degree $|S_U|$.

Since $S_U$ is symmetric and generates $\mathbb{Z}_p^f$:
- **Case 1 ($p$ odd, $f \ge 2$):** Every non-trivial element of $U_q$ has odd order $p$, so $|S_U| \ge 2f \ge 4 \ge 3$ and $\mathrm{Cay}(U_q, S_U)$ is non-bipartite. By **Chen–Quimpo (1981)**, **every** column $C_i$ is **Hamiltonian-connected**.
  *Inductive Column-Splice Claim:* For any contiguous chain of columns $C_m, C_{m+1}, \dots, C_{k-1}$ and any distinct $y_{\mathrm{in}} \neq y_{\mathrm{out}} \in \mathbb{F}_q$, $C_m \cup \dots \cup C_{k-1}$ admits a Hamiltonian path from $(y_{\mathrm{in}}, C_m)$ to $(y_{\mathrm{out}}, C_m)$.
  *Proof:* Base case $m = k - 1$ is Hamiltonian-connectedness of $C_{k-1}$. For $m < k - 1$, take a Hamiltonian path $P$ of $C_m$ from $y_{\mathrm{in}}$ to $y_{\mathrm{out}}$, pick any edge $\{a, b\}$ of $P$ (necessarily $a \neq b$), delete $\{a, b\}$, cross via the $s_m$-matching to $(a', C_{m+1})$, traverse the inductive Hamiltonian path of $C_{m+1} \cup \dots \cup C_{k-1}$ from $a'$ to $b'$ (distinct since the matching is a bijection!), cross back to $(b, C_m)$, and finish $P$ to $y_{\mathrm{out}}$. $\square$

  Now for **any** target $(y^*, c_m)$ with $1 \le m \le k - 1$: traverse $C_0 \to C_1 \to \dots \to C_{m-1}$ forward (using Hamiltonian-connectedness of each column $C_i$, choosing the exit of $C_{m-1}$ so that its matched neighbor $y_{\mathrm{in}} \in C_m$ satisfies $y_{\mathrm{in}} \neq y^*$, which is possible since $q \ge 9 \ge 3$), and finish $C_m \cup \dots \cup C_{k-1}$ from $(y_{\mathrm{in}}, C_m)$ to $(y^*, C_m)$ via the Inductive Column-Splice Claim!

- **Case 2 ($p = 2$, $q = 2^f \ge 8$, so $f \ge 3$):** Here $|S_U| \ge f \ge 3$. If $\mathrm{Cay}(U_q, S_U)$ is non-bipartite, Chen–Quimpo (1981) gives Hamiltonian-connectedness and Case 1 applies verbatim. Suppose instead that $\mathrm{Cay}(U_q, S_U)$ is **bipartite**, with unique $\mathbb{F}_2$-linear bipartition functional $\phi_0 : \mathbb{F}_{2^f} \to \mathbb{F}_2$ (taking value $1$ on every $u \in S_U$). By Chen–Quimpo (1981), every column $C_i$ is **Hamiltonian-laceable** with respect to its induced $\mathbb{F}_2$-linear bipartition functional $\phi_{c_i}(y) := \phi_0(\lambda^{-c_i} y)$.
  Crucially, for any two distinct columns $c_i \neq c_j$ ($0 \le c_i \neq c_j < 2^f - 1$), $\phi_{c_i} \neq \phi_{c_j}$: indeed, $\phi_0((\lambda^{-c_i} + \lambda^{-c_j}) y) = 0$ for all $y \in \mathbb{F}_{2^f}$ is impossible because $\lambda^{-c_i} + \lambda^{-c_j} \in \mathbb{F}_{2^f}^\times$ is non-zero and $\phi_0 \not\equiv 0$.
  1. *Inductive Laceable Splice on $C_m \cup \dots \cup C_{k-1}$:* For any $y_{\mathrm{in}}, y_{\mathrm{out}} \in \mathbb{F}_{2^f}$ with $\phi_{c_m}(y_{\mathrm{in}}) \neq \phi_{c_m}(y_{\mathrm{out}})$, take a Hamiltonian path $P$ of $C_m$ from $y_{\mathrm{in}}$ to $y_{\mathrm{out}}$. Let $M_m : \mathbb{F}_{2^f} \to \mathbb{F}_{2^f}$ be the affine bijection $y \mapsto y + v_m \lambda^{c_m}$ induced by the matching edge $s_m = (v_m, c_{m+1} - c_m)$. Because $\phi_{c_{m+1}} \circ M_m$ is a non-constant affine functional on $\mathbb{F}_{2^f}$ and $P$ visits **all** $2^f$ vertices of $\mathbb{F}_{2^f}$, there **must** exist at least one edge $\{a, b\}$ along $P$ such that $\phi_{c_{m+1}}(M_m(a)) \neq \phi_{c_{m+1}}(M_m(b))$. Deleting $\{a, b\}$ and splicing into the inductive Hamiltonian path of $C_{m+1} \cup \dots \cup C_{k-1}$ from $M_m(a)$ to $M_m(b)$ completes the induction!
  2. *Forward-Arc Parity Matching:* For any $1 \le m \le k - 1$ and any $y^* \in \mathbb{F}_{2^f}$, traverse $C_0 \to \dots \to C_{m-1}$ forward. At the exit of $C_{m-1}$ (entered at $y_{\mathrm{prev}}$), we need $y_{\mathrm{exit}} \in \mathbb{F}_{2^f}$ satisfying both $\phi_{c_{m-1}}(y_{\mathrm{exit}}) = 1 - \phi_{c_{m-1}}(y_{\mathrm{prev}})$ and $\phi_{c_m}(M_{m-1}(y_{\mathrm{exit}})) = 1 - \phi_{c_m}(y^*)$. Because $\phi_{c_{m-1}}$ and $\phi_{c_m} \circ M_{m-1}$ have distinct non-zero linear parts ($\phi_{c_{m-1}} \neq \phi_{c_m}$), the pair $(\phi_{c_{m-1}}(y), \phi_{c_m}(M_{m-1}(y)))$ takes all four values in $\mathbb{F}_2^2$ equally often ($2^{f-2} \ge 2$ times each, as $f \ge 3$). Hence a valid $y_{\mathrm{exit}}$ always exists, and concatenating with the Inductive Laceable Splice on $C_m \cup \dots \cup C_{k-1}$ yields a Hamiltonian path $(0, 0) \to (y^*, c_m)$ for every $y^* \in \mathbb{F}_{2^f}$ and every $m \in \{1, \dots, k - 1\}$. $\blacksquare$

*(Machine verification in `theory/borel_prime_proof_verify.js` Part 5: Constructor C verified 100% of all $k - 1$ non-$U_q$ cosets deterministically on $B_8$ (48/48), $B_9$ (27/27), $B_{16}$ (224/224), and $B_{25}$ (275/275) — 574/574 verified paths, 0 failures.)*

---

### Exhaustive Verification Summary Across All 9 Borel Groups ($B_7$ through $B_{25}$)

Every single $\mathrm{Aut}(B_q)$-orbit of minimal symmetric generating sets across **5 prime-order** and **4 prime-power** Borel groups was exhaustively enumerated, classified, and verified for **full Hamiltonian-connectedness / Hamiltonian-laceability** (with 100% independent path post-verification in `theory/borel_prime_proof_verify.js`, saved to `theory/borel_prime_results.json`):

| Borel Group | $q = p^f$ | Order | $k$ | $|\mathrm{Aut}(B_q)|$ | Orbits | Total MSGS | Case I / IIa / IIb | Non-Bip HC | Bip HL | Verified HC/HL Paths | Det. Constructor Verified |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: | :---: | ---: | :--- |
| $B_7$ | $7^1$ | 21 | 3 | 42 | 2 | 42 | 1 / 1 / 0 | **2 / 2** | 0 / 0 | 22 | Case I: 14/14 (2/2 cosets) |
| $B_{11}$ | $11^1$ | 55 | 5 | 110 | 5 | 330 | 2 / 2 / 1 | **5 / 5** | 0 / 0 | 170 | Case I: 88/88 (4/4 cosets) |
| $B_{13}$ | $13^1$ | 78 | 6 | 156 | 6 | 702 | 2 / 1 / 3 | **4 / 4** | **2 / 2** | 296 | Case I: 130/130; IIa: 26/26 |
| $B_{17}$ | $17^1$ | 136 | 8 | 272 | 9 | 1,904 | 2 / 2 / 5 | **6 / 6** | **3 / 3** | 822 | Case I: 238/238; IIa: 34/34 |
| $B_{19}$ | $19^1$ | 171 | 9 | 342 | 12 | 3,078 | 3 / 3 / 6 | **12 / 12** | 0 / 0 | 1,554 | Case I: 456/456 (8/8 cosets) |
| **Prime Subtotal** | | | | | **34** | **6,056** | **10 / 9 / 15** | **29 / 29** | **5 / 5** | **2,864** | **100% PASS (0 failures)** |
| $B_8$ | $2^3$ | 56 | 7 | 168 | 3 | 420 | 1 / 1 / 1 | **3 / 3** | 0 / 0 | 141 | Unip-Gen: 48/48 (6/6 cosets) |
| $B_9$ | $3^2$ | 36 | 4 | 144 | 3 | 144 | 1 / 1 / 1 | **2 / 2** | **1 / 1** | 37 | Unip-Gen: 27/27 (3/3 cosets) |
| $B_{16}$ | $2^4$ | 240 | 15 | 960 | 9 | 6,720 | 2 / 1 / 6 | **9 / 9** | 0 / 0 | 1,697 | Unip-Gen: 224/224 (14/14 cosets) |
| $B_{25}$ | $5^2$ | 300 | 12 | 1,200 | 13 | 9,600 | 3 / 1 / 9 | **10 / 10** | **3 / 3** | 2,170 | Unip-Gen: 275/275 (11/11 cosets) |
| **Prime-Power Subtotal** | | | | | **28** | **16,884** | **7 / 4 / 17** | **24 / 24** | **4 / 4** | **4,045** | **100% PASS (0 failures)** |
| **Grand Total (9 Groups)** | | | | | **62** | **22,940** | **17 / 13 / 32** | **53 / 53 (100%)** | **9 / 9 (100%)** | **6,909** | **ZERO EXCEPTIONS** |

*(Additional deterministic large-prime stress tests in `theory/borel_prime_proof_verify.js`: Constructor A verified $B_{23}$ (order 253, 10/10 cosets, 230/230 paths) and $B_{29}$ (order 406, 13/13 cosets, 377/377 paths); Constructor B verified $B_{29}$ (58/58 paths) and $B_{37}$ (order 666, 74/74 paths).)*

### Honest Algebraic Boundary for Non-Prime $q = p^f$ ($f \ge 2$)
Why does Theorem 2.2b (minimal Case I) not immediately extend to minimal Case I orbits of non-prime $B_{p^f}$ ($f \ge 2$)?
1. **Irreducible $K_q$-action forces rank-$1$ $S_B \cap U_q$:** For every prime power $q = p^f \ge 7$, $|K_q| = (q - 1)/d > q/p = p^{f-1}$, so $K_q$ acts irreducibly on $\mathbb{F}_q$ over $\mathbb{F}_p$. Hence a **single** atomic pair $\{u, u^{-1}\} \subseteq U_q$ together with a generating set of $T \cong C_k$ already generates $B_q$ (as observed in all 7 Case I orbits of $B_8, B_9, B_{16}, B_{25}$!).
2. **Column fragmentation:** Unlike prime $q = p$ (where each column $C_j$ is a single $p$-cycle), in a minimal Case I orbit of $B_{p^f}$ ($f \ge 2$) each column $C_j$ splits into $p^{f-1}$ vertex-disjoint $p$-cycles (or $2^{f-1}$ isolated edges for $p = 2$). Splicing these $p^{f-1}$ disconnected components requires multi-dimensional $\mathbb{F}_p$-subspace coupling across at least $f$ columns whose vertical steps $\{\lambda^{c_1}, \dots, \lambda^{c_f}\}$ form an $\mathbb{F}_p$-basis of $\mathbb{F}_q$.
3. **Subfield stabilizers in Subcase IIb:** When $q = p^f$ has proper subfields (e.g., $\mathbb{F}_5 \subset \mathbb{F}_{25}$), intermediate subgroups of $K_q$ stabilize proper $\mathbb{F}_p$-subspaces of $U_q$ (e.g., $\mathbb{F}_5 \rtimes C_4 \le B_{25}$ of order $20$), yielding richer rank-$3$ Subcase IIb MSGS (such as $B_{25}$ Orbits #7 `[6, 4, 2]` and #10 `[4, 3, 2]`). All 28/28 prime-power orbits across $B_8, B_9, B_{16}, B_{25}$ are exhaustively verified HC/HL, while a general all-prime-powers proof for minimal rank-$1$ unipotent generating sets ($f \ge 2$) and Subcase IIa/IIb remains open.
