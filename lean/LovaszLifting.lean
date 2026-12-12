/-
  LovaszLifting.lean
  Standalone Lean 4.33.1 formalization (zero Mathlib imports, zero `sorry`, zero custom `axiom`)
  of the core reduction and lifting theorems for Lovasz's Conjecture on finite Cayley graphs:

  1. Theorem 1a (Spanning Subgraph Monotonicity):
       S₀ ⊆ S ∧ HasHamiltonianCycle G S₀ → HasHamiltonianCycle G S.
  2. Theorem 1b (Automorphism Orbit Invariance):
       φ ∈ Aut(G) ∧ HasHamiltonianCycle G S → HasHamiltonianCycle G (φ(S)).
  3. Theorem 2 (Factor-Group Cyclic Voltage Lifting Lemma):
       A Hamiltonian cycle in Cay(Q, S_Q) whose lifted voltage v ∈ ℤ_m is invertible mod m
       (gcd(v, m) = 1) lifts explicitly to a Hamiltonian cycle in Q × ℤ_m.
  4. Theorem 3 (2-Transitive / Coset-Lifting Construction Theorem):
       m disjoint coset Hamiltonian paths linked by cyclic bridge edges concatenate into
       a Hamiltonian cycle of length m · h, together with:
       - Lemma 3a (Bridge-Avoidance Lemma for k ≥ 3), and
       - Lemma 3b (Bipartite Parity Cocycle Closure Lemma for even m).
  5. Section 6 — Lemma 2.7 (2-Factor Spanning-Path Splice Lemma on twisted C_m □ P_q) &
       Theorem 4 (Zero-Voltage s-Cycle 2-Factor Merge: Exact Zero-Voltage Closure,
       Variable-Length Cycle Concatenation, and Circle 2-Cut Topological Invariance).
  6. Section 7 — Theorem 5.1 (SNF Full-Rank Mod p Criterion & Theorem C 4-Case Completeness).
  7. Section 8 — Theorem 4.3 (Bridge Parity Cocycle Algebraic Identity &
       Boustrophedon Product Closure discharging `lemma3b_bipartite_parity_closure`).
-/

namespace LovaszLifting

-- ============================================================================
-- Section 0: Self-contained Elementary Arithmetic & Bijection Lemmas
-- ============================================================================

def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

def IsSurjective {α β : Type} (f : α → β) : Prop :=
  ∀ y, ∃ x, f x = y

def IsBijection {α β : Type} (f : α → β) : Prop :=
  IsInjective f ∧ IsSurjective f

theorem bij_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsBijection f) (hg : IsBijection g) : IsBijection (fun x => g (f x)) := by
  constructor
  · intro x y h
    exact hf.1 x y (hg.1 (f x) (f y) h)
  · intro z
    obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by dsimp only; rw [hx, hy]⟩

def nextIdx {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

theorem mul_pos_nat {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => omega
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      show 0 < (a' + 1) * (b' + 1)
      have h : (a' + 1) * (b' + 1) = a' * b' + a' + b' + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega

theorem div_lt_of_lt_mul_right {t q m : Nat} (_hq : 0 < q) (ht : t < q * m) : t / q < m := by
  by_cases hlt : t / q < m
  · exact hlt
  · exfalso
    have hle : m ≤ t / q := Nat.le_of_not_lt hlt
    have hmul : q * m ≤ q * (t / q) := Nat.mul_le_mul_left q hle
    have hdiv : q * (t / q) + t % q = t := Nat.div_add_mod t q
    omega

theorem div_lt_of_lt_mul_left {t m h : Nat} (hh : 0 < h) (ht : t < m * h) : t / h < m := by
  rw [Nat.mul_comm] at ht
  exact div_lt_of_lt_mul_right hh ht

theorem pair_lt_mul {r j q m : Nat} (hr : r < m) (hj : j < q) : r * q + j < q * m := by
  have h1 : r + 1 ≤ m := hr
  have h2 : q * (r + 1) ≤ q * m := Nat.mul_le_mul_left q h1
  have h3 : q * (r + 1) = r * q + q := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  omega

theorem pair_lt_mul_rev {i j m h : Nat} (hi : i < m) (hj : j < h) : i * h + j < m * h := by
  calc i * h + j < h * m := pair_lt_mul hi hj
    _ = m * h := Nat.mul_comm h m

theorem mul_add_div_mod_unique {q r j t : Nat} (hq : 0 < q) (hj : j < q)
    (heq : t = r * q + j) : t / q = r ∧ t % q = j := by
  have hda : q * (t / q) + t % q = t := Nat.div_add_mod t q
  have hml : t % q < q := Nat.mod_lt t hq
  have hcomm : r * q = q * r := Nat.mul_comm r q
  have hdiv : t / q = r := by
    by_cases heq' : t / q = r
    · exact heq'
    · exfalso
      rcases Nat.lt_or_gt_of_ne heq' with hlt | hgt
      · have hle : t / q + 1 ≤ r := hlt
        have hm : q * (t / q + 1) ≤ q * r := Nat.mul_le_mul_left q hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · have hle : r + 1 ≤ t / q := hgt
        have hm : q * (r + 1) ≤ q * (t / q) := Nat.mul_le_mul_left q hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
  refine ⟨hdiv, ?_⟩
  rw [hdiv] at hda
  omega

theorem add_mod_left_eq (a b m : Nat) : (a % m + b) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem add_mod_right_eq (a b m : Nat) : (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mul_mod_left_eq (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mul_mod_right_eq (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem add_mod_cancel_right {a₁ a₂ b m : Nat} (hm : 0 < m)
    (ha₁ : a₁ < m) (ha₂ : a₂ < m)
    (h : (a₁ + b) % m = (a₂ + b) % m) : a₁ = a₂ := by
  rw [← add_mod_right_eq a₁ b m, ← add_mod_right_eq a₂ b m] at h
  have hb : b % m < m := Nat.mod_lt b hm
  have hmod1 : (a₁ + b % m) % m = if a₁ + b % m < m then a₁ + b % m else a₁ + b % m - m := by
    by_cases hlt : a₁ + b % m < m
    · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    · rw [if_neg hlt]
      have hsub : a₁ + b % m - m < m := by omega
      have hdecomp : a₁ + b % m = (a₁ + b % m - m) + m := by omega
      calc (a₁ + b % m) % m = ((a₁ + b % m - m) + m) % m := by rw [← hdecomp]
        _ = (a₁ + b % m - m) % m := Nat.add_mod_right _ _
        _ = a₁ + b % m - m := Nat.mod_eq_of_lt hsub
  have hmod2 : (a₂ + b % m) % m = if a₂ + b % m < m then a₂ + b % m else a₂ + b % m - m := by
    by_cases hlt : a₂ + b % m < m
    · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    · rw [if_neg hlt]
      have hsub : a₂ + b % m - m < m := by omega
      have hdecomp : a₂ + b % m = (a₂ + b % m - m) + m := by omega
      calc (a₂ + b % m) % m = ((a₂ + b % m - m) + m) % m := by rw [← hdecomp]
        _ = (a₂ + b % m - m) % m := Nat.add_mod_right _ _
        _ = a₂ + b % m - m := Nat.mod_eq_of_lt hsub
  rw [hmod1, hmod2] at h
  by_cases h1 : a₁ + b % m < m <;> by_cases h2 : a₂ + b % m < m
  · rw [if_pos h1, if_pos h2] at h; omega
  · rw [if_pos h1, if_neg h2] at h; omega
  · rw [if_neg h1, if_pos h2] at h; omega
  · rw [if_neg h1, if_neg h2] at h; omega

theorem invertible_mod_imp_bijection {m v : Nat} (hm : 0 < m)
    (u : Nat) (hinv : (u * v) % m = 1 % m) :
    IsBijection (fun r : Fin m => (⟨(r.val * v) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  constructor
  · intro x y hxy
    have hval : (x.val * v) % m = (y.val * v) % m := congrArg Fin.val hxy
    have hx : x.val = ((x.val * v) * u) % m := by
      calc x.val = x.val % m := (Nat.mod_eq_of_lt x.isLt).symm
        _ = (x.val * 1) % m := by rw [Nat.mul_one]
        _ = (x.val * (1 % m)) % m := (mul_mod_right_eq _ _ _).symm
        _ = (x.val * ((u * v) % m)) % m := by rw [hinv]
        _ = (x.val * (u * v)) % m := mul_mod_right_eq _ _ _
        _ = ((x.val * v) * u) % m := by
            congr 1
            rw [Nat.mul_comm u v, ← Nat.mul_assoc]
    have hy : y.val = ((y.val * v) * u) % m := by
      calc y.val = y.val % m := (Nat.mod_eq_of_lt y.isLt).symm
        _ = (y.val * 1) % m := by rw [Nat.mul_one]
        _ = (y.val * (1 % m)) % m := (mul_mod_right_eq _ _ _).symm
        _ = (y.val * ((u * v) % m)) % m := by rw [hinv]
        _ = (y.val * (u * v)) % m := mul_mod_right_eq _ _ _
        _ = ((y.val * v) * u) % m := by
            congr 1
            rw [Nat.mul_comm u v, ← Nat.mul_assoc]
    apply Fin.ext
    rw [hx, hy, ← mul_mod_left_eq (x.val * v), ← mul_mod_left_eq (y.val * v), hval]
  · intro y
    refine ⟨⟨(y.val * u) % m, Nat.mod_lt _ hm⟩, ?_⟩
    apply Fin.ext
    show (((y.val * u) % m) * v) % m = y.val
    calc (((y.val * u) % m) * v) % m
        = ((y.val * u) * v) % m := mul_mod_left_eq _ _ _
      _ = (y.val * (u * v)) % m := by rw [Nat.mul_assoc]
      _ = (y.val * ((u * v) % m)) % m := (mul_mod_right_eq _ _ _).symm
      _ = (y.val * (1 % m)) % m := by rw [hinv]
      _ = (y.val * 1) % m := mul_mod_right_eq _ _ _
      _ = y.val % m := by rw [Nat.mul_one]
      _ = y.val := Nat.mod_eq_of_lt y.isLt

-- ============================================================================
-- Section 1: Finite Groups, Cayley Graphs, and Hamiltonian Cycles
-- ============================================================================

structure FinGroup (n : Nat) where
  hn : 0 < n
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

namespace FinGroup

variable {n : Nat} (G : FinGroup n)

theorem inv_mul_cancel_left (a b : Fin n) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem mul_inv_cancel_left (a b : Fin n) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem inv_one : G.inv G.one = G.one := by
  calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.inv_mul G.one

theorem inv_inv (a : Fin n) : G.inv (G.inv a) = a := by
  calc G.inv (G.inv a)
      = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.inv_mul]
    _ = a := G.one_mul a

theorem mul_inv_rev (a b : Fin n) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
  calc G.inv (G.mul a b)
      = G.mul G.one (G.inv (G.mul a b)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)) (G.inv (G.mul a b)) := by rw [h]
    _ = G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul (G.inv b) (G.inv a)) G.one := by rw [G.mul_inv]
    _ = G.mul (G.inv b) (G.inv a) := G.mul_one _

end FinGroup

/-- A symmetric generating subset S ⊆ G \ {1} (irreflexive & inverse-closed). -/
def IsSymSet {n : Nat} (G : FinGroup n) (S : Fin n → Prop) : Prop :=
  ¬ S G.one ∧ ∀ s, S s → S (G.inv s)

/-- Undirected Cayley graph adjacency u ~ v iff u⁻¹ v ∈ S. -/
def CayleyAdj {n : Nat} (G : FinGroup n) (S : Fin n → Prop) (u v : Fin n) : Prop :=
  S (G.mul (G.inv u) v)

theorem cayley_adj_symm {n : Nat} (G : FinGroup n) (S : Fin n → Prop)
    (hS : IsSymSet G S) {u v : Fin n} (h : CayleyAdj G S u v) : CayleyAdj G S v u := by
  unfold CayleyAdj at *
  have hinv := hS.2 _ h
  rw [G.mul_inv_rev, G.inv_inv] at hinv
  exact hinv

/-- A Hamiltonian cycle in Cay(G, S) is a bijection c : Fin n → Fin n with consecutive steps in S. -/
def IsHamiltonianCycle {n : Nat} (G : FinGroup n) (S : Fin n → Prop) (c : Fin n → Fin n) : Prop :=
  IsBijection c ∧ ∀ i : Fin n, CayleyAdj G S (c i) (c (nextIdx G.hn i))

def HasHamiltonianCycle {n : Nat} (G : FinGroup n) (S : Fin n → Prop) : Prop :=
  ∃ c, IsHamiltonianCycle G S c

-- ============================================================================
-- Section 2: Theorem 1 — Spanning Subgraph & Automorphism Orbit Reduction
-- ============================================================================

/-- Theorem 1a (Spanning Subgraph Monotonicity):
    If S₀ ⊆ S and Cay(G, S₀) has a Hamiltonian cycle, then Cay(G, S) has a Hamiltonian cycle. -/
theorem theorem1a_spanning_subgraph_mono {n : Nat} (G : FinGroup n)
    (S₀ S : Fin n → Prop) (hsub : ∀ x, S₀ x → S x)
    (h : HasHamiltonianCycle G S₀) : HasHamiltonianCycle G S := by
  obtain ⟨c, hbij, hadj⟩ := h
  exact ⟨c, hbij, fun i => hsub _ (hadj i)⟩

/-- Group automorphism structure on FinGroup n. -/
structure GroupAut {n : Nat} (G : FinGroup n) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_mul : ∀ a b, toFun (G.mul a b) = G.mul (toFun a) (toFun b)

namespace GroupAut

variable {n : Nat} {G : FinGroup n} (φ : GroupAut G)

theorem toFun_bij : IsBijection φ.toFun := by
  constructor
  · intro x y h
    have := congrArg φ.invFun h
    rw [φ.left_inv, φ.left_inv] at this
    exact this
  · intro y
    exact ⟨φ.invFun y, φ.right_inv y⟩

theorem map_one : φ.toFun G.one = G.one := by
  have h1 : G.mul (φ.toFun G.one) (φ.toFun G.one) = G.mul (φ.toFun G.one) G.one := by
    rw [← φ.map_mul, G.one_mul, G.mul_one]
  calc φ.toFun G.one
      = G.mul (G.inv (φ.toFun G.one)) (G.mul (φ.toFun G.one) (φ.toFun G.one)) :=
        (G.inv_mul_cancel_left _ _).symm
    _ = G.mul (G.inv (φ.toFun G.one)) (G.mul (φ.toFun G.one) G.one) := by rw [h1]
    _ = G.one := G.inv_mul_cancel_left _ _

theorem map_inv (a : Fin n) : φ.toFun (G.inv a) = G.inv (φ.toFun a) := by
  have h : G.mul (φ.toFun a) (φ.toFun (G.inv a)) = G.one := by
    rw [← φ.map_mul, G.mul_inv, φ.map_one]
  calc φ.toFun (G.inv a)
      = G.mul (G.inv (φ.toFun a)) (G.mul (φ.toFun a) (φ.toFun (G.inv a))) :=
        (G.inv_mul_cancel_left _ _).symm
    _ = G.mul (G.inv (φ.toFun a)) G.one := by rw [h]
    _ = G.inv (φ.toFun a) := G.mul_one _

/-- Image of a subset S under φ. -/
def imageSet (S : Fin n → Prop) : Fin n → Prop :=
  fun y => ∃ s, S s ∧ φ.toFun s = y

theorem mem_image_iff (S : Fin n → Prop) (y : Fin n) :
    φ.imageSet S y ↔ S (φ.invFun y) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [φ.left_inv]
    exact hs
  · intro hy
    exact ⟨φ.invFun y, hy, φ.right_inv y⟩

end GroupAut

/-- Theorem 1b (Automorphism Orbit Invariance):
    If φ ∈ Aut(G) and Cay(G, S) has a Hamiltonian cycle, then Cay(G, φ(S)) has a Hamiltonian cycle. -/
theorem theorem1b_aut_invariant {n : Nat} (G : FinGroup n) (φ : GroupAut G)
    (S : Fin n → Prop) (h : HasHamiltonianCycle G S) :
    HasHamiltonianCycle G (φ.imageSet S) := by
  obtain ⟨c, hbij, hadj⟩ := h
  refine ⟨fun i => φ.toFun (c i), bij_comp hbij φ.toFun_bij, ?_⟩
  intro i
  unfold CayleyAdj
  rw [φ.mem_image_iff]
  have heq : G.mul (G.inv (φ.toFun (c i))) (φ.toFun (c (nextIdx G.hn i))) =
      φ.toFun (G.mul (G.inv (c i)) (c (nextIdx G.hn i))) := by
    rw [φ.map_mul, φ.map_inv]
  rw [heq, φ.left_inv]
  exact hadj i

-- ============================================================================
-- Section 3: Theorem 2 — Factor-Group Cyclic Voltage Lifting Lemma (Q × ℤ_m)
-- ============================================================================

/-- Adjacency in Cay(Q × ℤ_m, S_prod): (u, a) ~ (v, b) iff (u⁻¹v, (b - a) mod m) ∈ S_prod. -/
def ProdAdj {q m : Nat} (Q : FinGroup q) (hm : 0 < m)
    (S_prod : Fin q × Fin m → Prop) (x y : Fin q × Fin m) : Prop :=
  S_prod (Q.mul (Q.inv x.1) y.1, ⟨(y.2.val + m - x.2.val) % m, Nat.mod_lt _ hm⟩)

/-- Cumulative voltage prefix sum along a cycle of length q, reduced mod m. -/
def prefixVolt {q m : Nat} (hq : 0 < q) (α : Fin q → Fin m) : Nat → Nat
  | 0 => 0
  | k + 1 => (prefixVolt hq α k + (α ⟨k % q, Nat.mod_lt k hq⟩).val) % m

theorem mod_diff_after_add {a d m : Nat} (hm : 0 < m) (hd : d < m) :
    ((a + d) % m + m - a % m) % m = d := by
  have ha : a % m < m := Nat.mod_lt a hm
  have h1 : (a + d) % m = (a % m + d) % m := (add_mod_left_eq a d m).symm
  rw [h1]
  by_cases hlt : a % m + d < m
  · rw [Nat.mod_eq_of_lt hlt]
    have hsub : a % m + d + m - a % m = d + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hsub1 : a % m + d - m < m := by omega
    have hdecomp : a % m + d = (a % m + d - m) + m := by omega
    rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hsub1]
    have hsub2 : a % m + d - m + m - a % m = d := by omega
    rw [hsub2, Nat.mod_eq_of_lt hd]

/-- Theorem 2 (Factor-Group Lifting Lemma for Cyclic Voltage):
    Given a Hamiltonian cycle cQ of Q with step generators sQ(i) = cQ(i)⁻¹ cQ(i+1)
    lifting to edges (sQ(i), α(i)) ∈ S_prod in Q × ℤ_m, if the net cycle voltage
    v = prefixVolt(q) is invertible modulo m (∃ u, u·v ≡ 1 (mod m)), then the
    explicitly constructed walk cLift of length q·m is a Hamiltonian cycle of
    Cay(Q × ℤ_m, S_prod). -/
theorem theorem2_factor_group_voltage_lift
    {q m : Nat} (Q : FinGroup q) (hm : 0 < m)
    (S_prod : Fin q × Fin m → Prop)
    (cQ : Fin q → Fin q) (hcQ_bij : IsBijection cQ)
    (sQ : Fin q → Fin q)
    (hsQ_step : ∀ i : Fin q, Q.mul (Q.inv (cQ i)) (cQ (nextIdx Q.hn i)) = sQ i)
    (α : Fin q → Fin m)
    (hLiftEdge : ∀ i : Fin q, S_prod (sQ i, α i))
    (u : Nat) (hCoprime : (u * prefixVolt Q.hn α q) % m = 1 % m) :
    ∃ cLift : Fin (q * m) → Fin q × Fin m,
      IsBijection cLift ∧
      ∀ t : Fin (q * m),
        ProdAdj Q hm S_prod (cLift t) (cLift (nextIdx (mul_pos_nat Q.hn hm) t)) := by
  let v := prefixVolt Q.hn α q
  let hqm : 0 < q * m := mul_pos_nat Q.hn hm
  let shift : Fin m → Fin m := fun r => ⟨(r.val * v) % m, Nat.mod_lt _ hm⟩
  have hShiftBij : IsBijection shift := invertible_mod_imp_bijection hm u hCoprime
  let cLift : Fin (q * m) → Fin q × Fin m := fun t =>
    (cQ ⟨t.val % q, Nat.mod_lt _ Q.hn⟩,
     ⟨((t.val / q) * v + prefixVolt Q.hn α (t.val % q)) % m, Nat.mod_lt _ hm⟩)
  refine ⟨cLift, ?_, ?_⟩
  · -- Part 1: Bijectivity of cLift
    constructor
    · -- Injectivity
      intro t₁ t₂ heq
      have h1 : cQ ⟨t₁.val % q, Nat.mod_lt _ Q.hn⟩ = cQ ⟨t₂.val % q, Nat.mod_lt _ Q.hn⟩ :=
        congrArg Prod.fst heq
      have hmod_fin : (⟨t₁.val % q, Nat.mod_lt _ Q.hn⟩ : Fin q) =
          ⟨t₂.val % q, Nat.mod_lt _ Q.hn⟩ := hcQ_bij.1 _ _ h1
      have hmod : t₁.val % q = t₂.val % q := congrArg Fin.val hmod_fin
      have h2 : ((t₁.val / q) * v + prefixVolt Q.hn α (t₁.val % q)) % m =
          ((t₂.val / q) * v + prefixVolt Q.hn α (t₂.val % q)) % m :=
        congrArg (fun p => p.2.val) heq
      rw [hmod] at h2
      have h2' : (((t₁.val / q) * v) % m + prefixVolt Q.hn α (t₂.val % q)) % m =
          (((t₂.val / q) * v) % m + prefixVolt Q.hn α (t₂.val % q)) % m := by
        rw [add_mod_left_eq, add_mod_left_eq]
        exact h2
      have hmul_mod : ((t₁.val / q) * v) % m = ((t₂.val / q) * v) % m :=
        add_mod_cancel_right hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h2'
      have hd₁ : t₁.val / q < m := div_lt_of_lt_mul_right Q.hn t₁.isLt
      have hd₂ : t₂.val / q < m := div_lt_of_lt_mul_right Q.hn t₂.isLt
      have hshift_eq : shift ⟨t₁.val / q, hd₁⟩ = shift ⟨t₂.val / q, hd₂⟩ := by
        apply Fin.ext
        exact hmul_mod
      have hdiv_fin := hShiftBij.1 _ _ hshift_eq
      have hdiv : t₁.val / q = t₂.val / q := congrArg Fin.val hdiv_fin
      apply Fin.ext
      have e1 : q * (t₁.val / q) + t₁.val % q = t₁.val := Nat.div_add_mod t₁.val q
      have e2 : q * (t₂.val / q) + t₂.val % q = t₂.val := Nat.div_add_mod t₂.val q
      rw [← e1, ← e2, hdiv, hmod]
    · -- Surjectivity
      intro ⟨x, y⟩
      obtain ⟨j, hj⟩ := hcQ_bij.2 x
      let pv := prefixVolt Q.hn α j.val
      let target : Fin m := ⟨(y.val + m - pv % m) % m, Nat.mod_lt _ hm⟩
      obtain ⟨r, hr⟩ := hShiftBij.2 target
      have ht_lt : r.val * q + j.val < q * m := pair_lt_mul r.isLt j.isLt
      refine ⟨⟨r.val * q + j.val, ht_lt⟩, ?_⟩
      have hdm := mul_add_div_mod_unique Q.hn j.isLt (rfl : r.val * q + j.val = r.val * q + j.val)
      apply Prod.ext
      · show cQ ⟨(r.val * q + j.val) % q, _⟩ = x
        have hfin : (⟨(r.val * q + j.val) % q, Nat.mod_lt _ Q.hn⟩ : Fin q) = j := by
          apply Fin.ext; exact hdm.2
        rw [hfin, hj]
      · apply Fin.ext
        show (((r.val * q + j.val) / q) * v + prefixVolt Q.hn α ((r.val * q + j.val) % q)) % m = y.val
        rw [hdm.1, hdm.2]
        have hrv : (r.val * v) % m = target.val := congrArg Fin.val hr
        have hpv_lt : pv % m < m := Nat.mod_lt pv hm
        calc (r.val * v + pv) % m
            = ((r.val * v) % m + pv % m) % m := Nat.add_mod _ _ _
          _ = (target.val + pv % m) % m := by rw [hrv]
          _ = (((y.val + m - pv % m) % m) + pv % m) % m := rfl
          _ = ((y.val + m - pv % m) + pv % m) % m := add_mod_left_eq _ _ _
          _ = (y.val + m) % m := by congr 1; omega
          _ = y.val % m := Nat.add_mod_right y.val m
          _ = y.val := Nat.mod_eq_of_lt y.isLt
  · -- Part 2: Adjacency of consecutive vertices in cLift
    intro t
    unfold ProdAdj
    let step : Fin q := ⟨t.val % q, Nat.mod_lt _ Q.hn⟩
    let r : Nat := t.val / q
    have hr_lt : r < m := div_lt_of_lt_mul_right Q.hn t.isLt
    have hdecomp : t.val = r * q + step.val := by
      have h := Nat.div_add_mod t.val q
      rw [Nat.mul_comm] at h
      exact h.symm
    by_cases hwrap : step.val + 1 < q
    · -- Case 1: staying inside the same turn r (step + 1 < q)
      have ht1_lt : t.val + 1 < q * m := by
        have h := pair_lt_mul hr_lt hwrap
        omega
      have hnext_val : (nextIdx hqm t).val = t.val + 1 := Nat.mod_eq_of_lt ht1_lt
      have hdm' := mul_add_div_mod_unique Q.hn hwrap (by omega : t.val + 1 = r * q + (step.val + 1))
      have hnext_q : (⟨(nextIdx hqm t).val % q, Nat.mod_lt _ Q.hn⟩ : Fin q) = nextIdx Q.hn step := by
        apply Fin.ext
        show (nextIdx hqm t).val % q = (step.val + 1) % q
        rw [hnext_val, hdm'.2, Nat.mod_eq_of_lt hwrap]
      have hfst : Q.mul (Q.inv (cLift t).1) (cLift (nextIdx hqm t)).1 = sQ step := by
        show Q.mul (Q.inv (cQ step)) (cQ ⟨(nextIdx hqm t).val % q, _⟩) = sQ step
        rw [hnext_q]
        exact hsQ_step step
      have hsnd : (⟨((cLift (nextIdx hqm t)).2.val + m - (cLift t).2.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = α step := by
        apply Fin.ext
        show (((nextIdx hqm t).val / q * v + prefixVolt Q.hn α ((nextIdx hqm t).val % q)) % m + m -
            (r * v + prefixVolt Q.hn α step.val) % m) % m = (α step).val
        rw [hnext_val, hdm'.1, hdm'.2]
        have hpv_step : prefixVolt Q.hn α (step.val + 1) =
            (prefixVolt Q.hn α step.val + (α step).val) % m := by
          have hdef : prefixVolt Q.hn α (step.val + 1) =
              (prefixVolt Q.hn α step.val + (α ⟨step.val % q, Nat.mod_lt _ Q.hn⟩).val) % m := rfl
          have hsmod : (⟨step.val % q, Nat.mod_lt _ Q.hn⟩ : Fin q) = step := by
            apply Fin.ext; exact Nat.mod_eq_of_lt step.isLt
          rw [hdef, hsmod]
        rw [hpv_step]
        have hmerge : (r * v + (prefixVolt Q.hn α step.val + (α step).val) % m) % m =
            ((r * v + prefixVolt Q.hn α step.val) + (α step).val) % m := by
          rw [add_mod_right_eq, ← Nat.add_assoc]
        rw [hmerge]
        exact mod_diff_after_add hm (α step).isLt
      have hpair : (Q.mul (Q.inv (cLift t).1) (cLift (nextIdx hqm t)).1,
          (⟨((cLift (nextIdx hqm t)).2.val + m - (cLift t).2.val) % m, Nat.mod_lt _ hm⟩ : Fin m)) =
          (sQ step, α step) := Prod.ext hfst hsnd
      rw [hpair]
      exact hLiftEdge step
    · -- Case 2: wrapping from step = q - 1 to step = 0 in turn (r + 1) % m
      have hstep_eq : step.val + 1 = q := by omega
      have hstep_next_val : (nextIdx Q.hn step).val = 0 := by
        show (step.val + 1) % q = 0
        rw [hstep_eq, Nat.mod_self]
      have hpv_q : (prefixVolt Q.hn α step.val + (α step).val) % m = v := by
        have h1 : v = prefixVolt Q.hn α (step.val + 1) := by
          show prefixVolt Q.hn α q = prefixVolt Q.hn α (step.val + 1)
          rw [hstep_eq]
        have hdef : prefixVolt Q.hn α (step.val + 1) =
            (prefixVolt Q.hn α step.val + (α ⟨step.val % q, Nat.mod_lt _ Q.hn⟩).val) % m := rfl
        have hsmod : (⟨step.val % q, Nat.mod_lt _ Q.hn⟩ : Fin q) = step := by
          apply Fin.ext; exact Nat.mod_eq_of_lt step.isLt
        rw [h1, hdef, hsmod]
      have hnext_zero_mod : (nextIdx hqm t).val % q = 0 := by
        by_cases hr1 : r + 1 < m
        · have ht1_lt : t.val + 1 < q * m := by
            have h := pair_lt_mul hr1 Q.hn
            have hcomm : (r + 1) * q = r * q + q := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hnv : (nextIdx hqm t).val = (r + 1) * q + 0 := by
            rw [show (nextIdx hqm t).val = t.val + 1 from Nat.mod_eq_of_lt ht1_lt]
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact (mul_add_div_mod_unique Q.hn Q.hn hnv).2
        · have hr_end : r + 1 = m := by omega
          have ht1_eq : t.val + 1 = q * m := by
            have hcomm : m * q = q * m := Nat.mul_comm m q
            have h2 : (r + 1) * q = r * q + q := by rw [Nat.add_mul, Nat.one_mul]
            rw [hr_end] at h2
            omega
          have hnv : (nextIdx hqm t).val = 0 := by
            show (t.val + 1) % (q * m) = 0
            rw [ht1_eq, Nat.mod_self]
          rw [hnv, Nat.zero_mod]
      have hnext_q : (⟨(nextIdx hqm t).val % q, Nat.mod_lt _ Q.hn⟩ : Fin q) = nextIdx Q.hn step := by
        apply Fin.ext
        show (nextIdx hqm t).val % q = (nextIdx Q.hn step).val
        rw [hnext_zero_mod, hstep_next_val]
      have hfst : Q.mul (Q.inv (cLift t).1) (cLift (nextIdx hqm t)).1 = sQ step := by
        show Q.mul (Q.inv (cQ step)) (cQ ⟨(nextIdx hqm t).val % q, _⟩) = sQ step
        rw [hnext_q]
        exact hsQ_step step
      have hnext_coord : (((nextIdx hqm t).val / q) * v + prefixVolt Q.hn α ((nextIdx hqm t).val % q)) % m =
          ((r * v + prefixVolt Q.hn α step.val) + (α step).val) % m := by
        rw [hnext_zero_mod]
        have hpv0 : prefixVolt Q.hn α 0 = 0 := rfl
        rw [hpv0, Nat.add_zero]
        have hrhs : ((r * v + prefixVolt Q.hn α step.val) + (α step).val) % m = ((r + 1) * v) % m := by
          calc ((r * v + prefixVolt Q.hn α step.val) + (α step).val) % m
              = (r * v + (prefixVolt Q.hn α step.val + (α step).val)) % m := by rw [Nat.add_assoc]
            _ = (r * v + (prefixVolt Q.hn α step.val + (α step).val) % m) % m := (add_mod_right_eq _ _ _).symm
            _ = (r * v + v) % m := by rw [hpv_q]
            _ = ((r + 1) * v) % m := by rw [Nat.add_mul, Nat.one_mul]
        rw [hrhs]
        by_cases hr1 : r + 1 < m
        · have ht1_lt : t.val + 1 < q * m := by
            have h := pair_lt_mul hr1 Q.hn
            have hcomm : (r + 1) * q = r * q + q := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hnv : (nextIdx hqm t).val = (r + 1) * q + 0 := by
            rw [show (nextIdx hqm t).val = t.val + 1 from Nat.mod_eq_of_lt ht1_lt]
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [(mul_add_div_mod_unique Q.hn Q.hn hnv).1]
        · have hr_end : r + 1 = m := by omega
          have ht1_eq : t.val + 1 = q * m := by
            have hcomm : m * q = q * m := Nat.mul_comm m q
            have h2 : (r + 1) * q = r * q + q := by rw [Nat.add_mul, Nat.one_mul]
            rw [hr_end] at h2
            omega
          have hnv : (nextIdx hqm t).val = 0 := by
            show (t.val + 1) % (q * m) = 0
            rw [ht1_eq, Nat.mod_self]
          rw [hnv, Nat.zero_div, Nat.zero_mul, Nat.zero_mod, hr_end, Nat.mul_mod_right]
      have hsnd : (⟨((cLift (nextIdx hqm t)).2.val + m - (cLift t).2.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = α step := by
        apply Fin.ext
        show (((nextIdx hqm t).val / q * v + prefixVolt Q.hn α ((nextIdx hqm t).val % q)) % m + m -
            (r * v + prefixVolt Q.hn α step.val) % m) % m = (α step).val
        rw [hnext_coord]
        exact mod_diff_after_add hm (α step).isLt
      have hpair : (Q.mul (Q.inv (cLift t).1) (cLift (nextIdx hqm t)).1,
          (⟨((cLift (nextIdx hqm t)).2.val + m - (cLift t).2.val) % m, Nat.mod_lt _ hm⟩ : Fin m)) =
          (sQ step, α step) := Prod.ext hfst hsnd
      rw [hpair]
      exact hLiftEdge step

-- ============================================================================
-- Section 4: Theorem 3 — 2-Transitive / Coset-Lifting Construction Theorem
-- ============================================================================

/-- Theorem 3 (Coset-Lifting Concatenation Theorem):
    Suppose a graph (V, Adj) is partitioned into m disjoint cosets of size h (m, h > 0),
    with a Hamiltonian path P(i, 0) ~ P(i, 1) ~ ... ~ P(i, h-1) inside each coset C_i,
    and bridge edges P(i, h-1) ~ P((i+1) mod m, 0) linking consecutive cosets cyclically.
    Then the concatenation t ↦ P(t / h, t % h) is a valid Hamiltonian cycle of length m·h. -/
theorem theorem3_coset_lifting_concat
    {V : Type} {m h : Nat} (hm : 0 < m) (hh : 0 < h)
    (Adj : V → V → Prop)
    (P : Fin m × Fin h → V)
    (hPartBij : IsBijection P)
    (hInternal : ∀ (i : Fin m) (j : Fin h) (hj : j.val + 1 < h),
      Adj (P (i, j)) (P (i, ⟨j.val + 1, hj⟩)))
    (hBridge : ∀ (i : Fin m),
      Adj (P (i, ⟨h - 1, by omega⟩)) (P (nextIdx hm i, ⟨0, hh⟩))) :
    ∃ C : Fin (m * h) → V,
      IsBijection C ∧
      ∀ t : Fin (m * h), Adj (C t) (C (nextIdx (mul_pos_nat hm hh) t)) := by
  let hmh : 0 < m * h := mul_pos_nat hm hh
  let decode : Fin (m * h) → Fin m × Fin h := fun t =>
    (⟨t.val / h, div_lt_of_lt_mul_left hh t.isLt⟩, ⟨t.val % h, Nat.mod_lt _ hh⟩)
  have hDecodeBij : IsBijection decode := by
    constructor
    · intro t₁ t₂ heq
      have hd : t₁.val / h = t₂.val / h := congrArg (fun p => p.1.val) heq
      have hr : t₁.val % h = t₂.val % h := congrArg (fun p => p.2.val) heq
      apply Fin.ext
      have e1 : h * (t₁.val / h) + t₁.val % h = t₁.val := Nat.div_add_mod t₁.val h
      have e2 : h * (t₂.val / h) + t₂.val % h = t₂.val := Nat.div_add_mod t₂.val h
      rw [← e1, ← e2, hd, hr]
    · intro ⟨i, j⟩
      have ht_lt : i.val * h + j.val < m * h := pair_lt_mul_rev i.isLt j.isLt
      refine ⟨⟨i.val * h + j.val, ht_lt⟩, ?_⟩
      have hdm := mul_add_div_mod_unique hh j.isLt (rfl : i.val * h + j.val = i.val * h + j.val)
      apply Prod.ext <;> apply Fin.ext
      · exact hdm.1
      · exact hdm.2
  let C : Fin (m * h) → V := fun t => P (decode t)
  refine ⟨C, bij_comp hDecodeBij hPartBij, ?_⟩
  intro t
  let i : Fin m := ⟨t.val / h, div_lt_of_lt_mul_left hh t.isLt⟩
  let j : Fin h := ⟨t.val % h, Nat.mod_lt _ hh⟩
  have hdecomp : t.val = i.val * h + j.val := by
    have e := Nat.div_add_mod t.val h
    rw [Nat.mul_comm] at e
    exact e.symm
  by_cases hj : j.val + 1 < h
  · -- Internal coset step
    have ht1_lt : t.val + 1 < m * h := by
      have h1 := pair_lt_mul_rev i.isLt hj
      omega
    have hnv : (nextIdx hmh t).val = t.val + 1 := Nat.mod_eq_of_lt ht1_lt
    have hdm' := mul_add_div_mod_unique hh hj (by omega : t.val + 1 = i.val * h + (j.val + 1))
    have hdec_next : decode (nextIdx hmh t) = (i, ⟨j.val + 1, hj⟩) := by
      apply Prod.ext <;> apply Fin.ext
      · show (nextIdx hmh t).val / h = i.val
        rw [hnv, hdm'.1]
      · show (nextIdx hmh t).val % h = j.val + 1
        rw [hnv, hdm'.2]
    show Adj (P (i, j)) (P (decode (nextIdx hmh t)))
    rw [hdec_next]
    exact hInternal i j hj
  · -- Bridge step across coset boundary (j = h - 1 → nextIdx i, 0)
    have hj_eq : j = ⟨h - 1, by omega⟩ := by
      have hj_lt : j.val < h := j.isLt
      apply Fin.ext; show j.val = h - 1; omega
    have hdec_next : decode (nextIdx hmh t) = (nextIdx hm i, ⟨0, hh⟩) := by
      by_cases hi : i.val + 1 < m
      · have ht1_lt : t.val + 1 < m * h := by
          have h1 := pair_lt_mul_rev hi hh
          have h2 : (i.val + 1) * h = i.val * h + h := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hnv : (nextIdx hmh t).val = (i.val + 1) * h + 0 := by
          rw [show (nextIdx hmh t).val = t.val + 1 from Nat.mod_eq_of_lt ht1_lt]
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hdm' := mul_add_div_mod_unique hh hh hnv
        apply Prod.ext <;> apply Fin.ext
        · show (nextIdx hmh t).val / h = (i.val + 1) % m
          rw [hdm'.1, Nat.mod_eq_of_lt hi]
        · exact hdm'.2
      · have hi_end : i.val + 1 = m := by omega
        have ht1_eq : t.val + 1 = m * h := by
          have h2 : (i.val + 1) * h = i.val * h + h := by rw [Nat.add_mul, Nat.one_mul]
          rw [hi_end] at h2
          omega
        have hnv : (nextIdx hmh t).val = 0 := by
          show (t.val + 1) % (m * h) = 0
          rw [ht1_eq, Nat.mod_self]
        apply Prod.ext <;> apply Fin.ext
        · show (nextIdx hmh t).val / h = (i.val + 1) % m
          rw [hnv, Nat.zero_div, hi_end, Nat.mod_self]
        · show (nextIdx hmh t).val % h = 0
          rw [hnv, Nat.zero_mod]
    show Adj (P (i, j)) (P (decode (nextIdx hmh t)))
    rw [hj_eq, hdec_next]
    exact hBridge i

-- ============================================================================
-- Section 5: Bridge-Avoidance & Bipartite Parity Cocycle Closure Lemmas
-- ============================================================================

/-- Lemma 3a (Bridge-Avoidance Lemma for k ≥ 3):
    In a 2-transitive coset-lifting step where each bridge set has size k ≥ 3,
    for any two forbidden endpoints a, b ∈ Fin k (specifically u_{m-1} and v₀ w⁻¹),
    there always exists a valid bridge x ∈ Fin k avoiding both. -/
theorem lemma3a_bridge_avoidance {k : Nat} (hk : 3 ≤ k) (a b : Fin k) :
    ∃ x : Fin k, x ≠ a ∧ x ≠ b := by
  by_cases ha0 : a.val = 0
  · by_cases hb1 : b.val = 1
    · exact ⟨⟨2, by omega⟩, fun h => by have : (2 : Nat) = a.val := congrArg Fin.val h; omega,
        fun h => by have : (2 : Nat) = b.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by have : (1 : Nat) = a.val := congrArg Fin.val h; omega,
        fun h => by have : (1 : Nat) = b.val := congrArg Fin.val h; omega⟩
  · by_cases hb0 : b.val = 0
    · by_cases ha1 : a.val = 1
      · exact ⟨⟨2, by omega⟩, fun h => by have : (2 : Nat) = a.val := congrArg Fin.val h; omega,
          fun h => by have : (2 : Nat) = b.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by have : (1 : Nat) = a.val := congrArg Fin.val h; omega,
          fun h => by have : (1 : Nat) = b.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have : (0 : Nat) = a.val := congrArg Fin.val h; omega,
        fun h => by have : (0 : Nat) = b.val := congrArg Fin.val h; omega⟩

/-- Helper: cumulative XOR (sum mod 2) of a list/sequence of parity signs eps(0..n-1). -/
def xorPrefix (eps : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorPrefix eps k) (eps k)

/-- Lemma 3b (Bipartite Parity Cocycle Closure Lemma for Even Coset Count m = q + 1):
    Along an even-length coset cycle (C₀, ..., C_{m-1}) (m = 2t, t > 0) with bipartite
    fibers, if we choose colors along the cycle by flipping color inside each coset
    C₁, ..., C_{m-1} (c_v(i) = !c_u(i)) and propagating across bridges via the parity
    cocycle c_u(i+1) = xor (c_v(i)) (eps(i)), and the total cocycle XOR around the
    cycle is `false` (i.e., product of signs in {±1} equals +1), then the return
    entry into C₀ AUTOMATICALLY satisfies c_u(0) = !c_v(0) (opposite color to v₀!). -/
theorem lemma3b_bipartite_parity_closure
    (m : Nat) (hm_even : ∃ t, m = 2 * t ∧ 0 < t)
    (eps : Nat → Bool) (hCocycleTrivial : xorPrefix eps m = false)
    (c_u c_v : Nat → Bool)
    (hBridgeProp : ∀ i, i < m → c_u (i + 1) = xor (c_v i) (eps i))
    (hFiberFlip : ∀ i, 0 < i → i < m → c_v i = !(c_u i)) :
    c_u m = !(c_v 0) := by
  have hFalseXor : ∀ b : Bool, xor false b = b := by intro b; cases b <;> rfl
  have hXorFalse : ∀ b : Bool, xor b false = b := by intro b; cases b <;> rfl
  have hInd : ∀ k, 0 < k → k ≤ m →
      c_u k = xor (if k % 2 = 1 then c_v 0 else !(c_v 0)) (xorPrefix eps k) := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        have h1 : (0 + 1) % 2 = 1 := rfl
        rw [if_pos h1]
        show c_u 1 = xor (c_v 0) (xor false (eps 0))
        rw [hFalseXor]
        exact hBridgeProp 0 (by omega)
      | succ k'' =>
        have hstep := hBridgeProp (k'' + 1) (by omega)
        have hflip := hFiberFlip (k'' + 1) (by omega) (by omega)
        have hprev := ih (by omega) (by omega)
        rw [hstep, hflip, hprev]
        have hxp : xorPrefix eps (k'' + 2) = xor (xorPrefix eps (k'' + 1)) (eps (k'' + 1)) := rfl
        rw [hxp]
        by_cases hpar : (k'' + 1) % 2 = 1
        · have hpar2 : ¬ ((k'' + 2) % 2 = 1) := by omega
          rw [if_pos hpar, if_neg hpar2]
          cases c_v 0 <;> cases xorPrefix eps (k'' + 1) <;> cases eps (k'' + 1) <;> rfl
        · have hpar2 : (k'' + 2) % 2 = 1 := by omega
          rw [if_neg hpar, if_pos hpar2]
          cases c_v 0 <;> cases xorPrefix eps (k'' + 1) <;> cases eps (k'' + 1) <;> rfl
  obtain ⟨t, rfl, ht⟩ := hm_even
  have hfinal := hInd (2 * t) (by omega) (Nat.le_refl _)
  have heven : ¬ ((2 * t) % 2 = 1) := by omega
  rw [if_neg heven, hCocycleTrivial, hXorFalse] at hfinal
  exact hfinal

-- ============================================================================
-- Section 6: Lemma 2.7 (2-Factor Spanning-Path Splice) &
--            Theorem 4 (Zero-Voltage s-Cycle 2-Factor Merge)
-- ============================================================================

theorem bij_of_inv {α β : Type} (f : α → β) (g : β → α)
    (hleft : ∀ x, g (f x) = x) (hright : ∀ y, f (g y) = y) : IsBijection f := by
  constructor
  · intro x₁ x₂ h
    have := congrArg g h
    rw [hleft, hleft] at this
    exact this
  · intro y
    exact ⟨g y, hright y⟩

/-- Cumulative modular twist along fibers 0, 1, ..., q-1. -/
def cumTwist {q m : Nat} (hq : 0 < q) (β : Fin q → Fin m) : Nat → Nat
  | 0 => 0
  | k + 1 => (cumTwist hq β k + (β ⟨k % q, Nat.mod_lt k hq⟩).val) % m

/-- Untwisted closed-form Hamiltonian walk on C_m □ P_q (q ≥ 2, m ≥ 3):
    - Steps 0 .. q*(m-1)-1 snake across columns 1 .. m-1 (alternating direction by row parity);
    - Steps q*(m-1) .. q*m-1 return up column 0 from row q-1 back to row 0. -/
def prismWalk {q m : Nat} (_hq : 2 ≤ q) (hm : 3 ≤ m) (t : Fin (q * m)) : Fin q × Fin m :=
  let hm1 : 0 < m - 1 := by omega
  if hreg : t.val < q * (m - 1) then
    let r := t.val / (m - 1)
    let c := t.val % (m - 1)
    have hr : r < q := div_lt_of_lt_mul_left hm1 hreg
    have hc : c < m - 1 := Nat.mod_lt t.val hm1
    if r % 2 = 0 then
      (⟨r, hr⟩, ⟨c + 1, by omega⟩)
    else
      (⟨r, hr⟩, ⟨m - 1 - c, by omega⟩)
  else
    let d := t.val - q * (m - 1)
    have hd : d < q := by
      have hqm : q * (m - 1) + q = q * m := by
        have h1 : m - 1 + 1 = m := by omega
        calc q * (m - 1) + q = q * (m - 1) + q * 1 := by rw [Nat.mul_one]
          _ = q * ((m - 1) + 1) := (Nat.mul_add q (m - 1) 1).symm
          _ = q * m := by rw [h1]
      have ht := t.isLt
      omega
    (⟨q - 1 - d, by omega⟩, ⟨0, by omega⟩)

/-- Explicit inverse of `prismWalk`. -/
def prismWalkInv {q m : Nat} (hq : 2 ≤ q) (hm : 3 ≤ m) (p : Fin q × Fin m) : Fin (q * m) :=
  let i := p.1
  let j := p.2
  have hqm : q * (m - 1) + q = q * m := by
    have h1 : m - 1 + 1 = m := by omega
    calc q * (m - 1) + q = q * (m - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * ((m - 1) + 1) := (Nat.mul_add q (m - 1) 1).symm
      _ = q * m := by rw [h1]
  if hj0 : j.val = 0 then
    ⟨q * (m - 1) + (q - 1 - i.val), by have := i.isLt; omega⟩
  else if i.val % 2 = 0 then
    have hc : j.val - 1 < m - 1 := by have := j.isLt; omega
    have hlt : i.val * (m - 1) + (j.val - 1) < q * (m - 1) := pair_lt_mul_rev i.isLt hc
    ⟨i.val * (m - 1) + (j.val - 1), by omega⟩
  else
    have hc : m - 1 - j.val < m - 1 := by have := j.isLt; omega
    have hlt : i.val * (m - 1) + (m - 1 - j.val) < q * (m - 1) := pair_lt_mul_rev i.isLt hc
    ⟨i.val * (m - 1) + (m - 1 - j.val), by omega⟩

theorem prismWalk_bij {q m : Nat} (hq : 2 ≤ q) (hm : 3 ≤ m) :
    IsBijection (prismWalk hq hm) := by
  have hm1 : 0 < m - 1 := by omega
  have hqm : q * (m - 1) + q = q * m := by
    have h1 : m - 1 + 1 = m := by omega
    calc q * (m - 1) + q = q * (m - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * ((m - 1) + 1) := (Nat.mul_add q (m - 1) 1).symm
      _ = q * m := by rw [h1]
  apply bij_of_inv (prismWalk hq hm) (prismWalkInv hq hm)
  · intro t
    unfold prismWalk
    by_cases hreg : t.val < q * (m - 1)
    · rw [dif_pos hreg]
      dsimp only
      have hda : (m - 1) * (t.val / (m - 1)) + t.val % (m - 1) = t.val := Nat.div_add_mod t.val (m - 1)
      have hcomm : t.val / (m - 1) * (m - 1) = (m - 1) * (t.val / (m - 1)) := Nat.mul_comm _ _
      have hc : t.val % (m - 1) < m - 1 := Nat.mod_lt t.val hm1
      by_cases hpar : (t.val / (m - 1)) % 2 = 0
      · rw [if_pos hpar]
        unfold prismWalkInv
        dsimp only
        have hnz : ¬ (t.val % (m - 1) + 1 = 0) := by omega
        rw [dif_neg hnz, if_pos hpar]
        apply Fin.ext
        show t.val / (m - 1) * (m - 1) + (t.val % (m - 1) + 1 - 1) = t.val
        omega
      · rw [if_neg hpar]
        unfold prismWalkInv
        dsimp only
        have hnz : ¬ (m - 1 - t.val % (m - 1) = 0) := by omega
        rw [dif_neg hnz, if_neg hpar]
        apply Fin.ext
        show t.val / (m - 1) * (m - 1) + (m - 1 - (m - 1 - t.val % (m - 1))) = t.val
        omega
    · rw [dif_neg hreg]
      dsimp only
      unfold prismWalkInv
      dsimp only
      rw [dif_pos rfl]
      apply Fin.ext
      have ht := t.isLt
      show q * (m - 1) + (q - 1 - (q - 1 - (t.val - q * (m - 1)))) = t.val
      omega
  · intro ⟨i, j⟩
    unfold prismWalkInv
    dsimp only
    by_cases hj : j.val = 0
    · rw [dif_pos hj]
      unfold prismWalk
      dsimp only
      have hge : ¬ (q * (m - 1) + (q - 1 - i.val) < q * (m - 1)) := by omega
      rw [dif_neg hge]
      apply Prod.ext <;> apply Fin.ext
      · have hi := i.isLt
        show q - 1 - (q * (m - 1) + (q - 1 - i.val) - q * (m - 1)) = i.val
        omega
      · show 0 = j.val
        exact hj.symm
    · rw [dif_neg hj]
      by_cases hpar : i.val % 2 = 0
      · rw [if_pos hpar]
        have hc : j.val - 1 < m - 1 := by have := j.isLt; omega
        have hlt : i.val * (m - 1) + (j.val - 1) < q * (m - 1) := pair_lt_mul_rev i.isLt hc
        have hdm := mul_add_div_mod_unique hm1 hc (rfl : i.val * (m - 1) + (j.val - 1) = i.val * (m - 1) + (j.val - 1))
        unfold prismWalk
        dsimp only
        rw [dif_pos hlt]
        have hpar' : (i.val * (m - 1) + (j.val - 1)) / (m - 1) % 2 = 0 := by rw [hdm.1]; exact hpar
        rw [if_pos hpar']
        apply Prod.ext <;> apply Fin.ext
        · exact hdm.1
        · show (i.val * (m - 1) + (j.val - 1)) % (m - 1) + 1 = j.val
          rw [hdm.2]; omega
      · rw [if_neg hpar]
        have hc : m - 1 - j.val < m - 1 := by have := j.isLt; omega
        have hlt : i.val * (m - 1) + (m - 1 - j.val) < q * (m - 1) := pair_lt_mul_rev i.isLt hc
        have hdm := mul_add_div_mod_unique hm1 hc (rfl : i.val * (m - 1) + (m - 1 - j.val) = i.val * (m - 1) + (m - 1 - j.val))
        unfold prismWalk
        dsimp only
        rw [dif_pos hlt]
        have hpar' : ¬ ((i.val * (m - 1) + (m - 1 - j.val)) / (m - 1) % 2 = 0) := by rw [hdm.1]; exact hpar
        rw [if_neg hpar']
        apply Prod.ext <;> apply Fin.ext
        · exact hdm.1
        · show m - 1 - (i.val * (m - 1) + (m - 1 - j.val)) % (m - 1) = j.val
          have := j.isLt; rw [hdm.2]; omega

/-- Untwisted C_m □ P_q Hamiltonian cycle adjacency lemma. -/
theorem prismWalk_adj {q m : Nat} (hq : 2 ≤ q) (hm : 3 ≤ m)
    (Adj : Fin q × Fin m → Fin q × Fin m → Prop)
    (hSymm : ∀ x y, Adj x y → Adj y x)
    (hCycle : ∀ (i : Fin q) (j : Fin m), Adj (i, j) (i, nextIdx (by omega : 0 < m) j))
    (hBridge : ∀ (i : Fin q) (hi : i.val + 1 < q) (j : Fin m),
      Adj (i, j) (⟨i.val + 1, hi⟩, j)) :
    ∀ t : Fin (q * m),
      Adj (prismWalk hq hm t) (prismWalk hq hm (nextIdx (mul_pos_nat (by omega) (by omega)) t)) := by
  intro t
  have hq_pos : 0 < q := by omega
  have hm_pos : 0 < m := by omega
  have hm1 : 0 < m - 1 := by omega
  have hqm_pos : 0 < q * m := mul_pos_nat hq_pos hm_pos
  have hqm : q * (m - 1) + q = q * m := by
    have h1 : m - 1 + 1 = m := by omega
    calc q * (m - 1) + q = q * (m - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * ((m - 1) + 1) := (Nat.mul_add q (m - 1) 1).symm
      _ = q * m := by rw [h1]
  change Adj (prismWalk hq hm t) (prismWalk hq hm (nextIdx hqm_pos t))
  by_cases hreg : t.val < q * (m - 1)
  · -- Region 1: snake on columns 1 .. m-1
    let r := t.val / (m - 1)
    let c := t.val % (m - 1)
    have hr : r < q := div_lt_of_lt_mul_left hm1 hreg
    have hc : c < m - 1 := Nat.mod_lt t.val hm1
    have hdecomp : t.val = r * (m - 1) + c := by
      have h := Nat.div_add_mod t.val (m - 1)
      rw [Nat.mul_comm] at h
      exact h.symm
    have ht1_lt : t.val + 1 < q * m := by omega
    have hnext_val : (nextIdx hqm_pos t).val = t.val + 1 := Nat.mod_eq_of_lt ht1_lt
    by_cases hc1 : c + 1 < m - 1
    · -- Case 1a: internal horizontal step inside row r
      have hreg' : (nextIdx hqm_pos t).val < q * (m - 1) := by
        have := pair_lt_mul_rev hr hc1
        omega
      have hdm' := mul_add_div_mod_unique hm1 hc1 (by omega : (nextIdx hqm_pos t).val = r * (m - 1) + (c + 1))
      unfold prismWalk
      rw [dif_pos hreg, dif_pos hreg']
      dsimp only
      by_cases hpar : r % 2 = 0
      · have hpar' : (nextIdx hqm_pos t).val / (m - 1) % 2 = 0 := by rw [hdm'.1]; exact hpar
        rw [if_pos hpar, if_pos hpar']
        show Adj (⟨r, hr⟩, ⟨c + 1, by omega⟩)
          (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩,
           ⟨(nextIdx hqm_pos t).val % (m - 1) + 1, by omega⟩)
        have hStep := hCycle ⟨r, hr⟩ ⟨c + 1, by omega⟩
        have hEq1 : (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩ : Fin q) = ⟨r, hr⟩ :=
          Fin.ext hdm'.1
        have hEq2 : (⟨(nextIdx hqm_pos t).val % (m - 1) + 1, by omega⟩ : Fin m) =
            nextIdx hm_pos ⟨c + 1, by omega⟩ := by
          apply Fin.ext
          show (nextIdx hqm_pos t).val % (m - 1) + 1 = (c + 1 + 1) % m
          rw [hdm'.2, Nat.mod_eq_of_lt (by omega)]
        rw [hEq1, hEq2]
        exact hStep
      · have hpar' : ¬ ((nextIdx hqm_pos t).val / (m - 1) % 2 = 0) := by rw [hdm'.1]; exact hpar
        rw [if_neg hpar, if_neg hpar']
        show Adj (⟨r, hr⟩, ⟨m - 1 - c, by omega⟩)
          (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩,
           ⟨m - 1 - (nextIdx hqm_pos t).val % (m - 1), by omega⟩)
        have hStep := hSymm _ _ (hCycle ⟨r, hr⟩ ⟨m - 1 - (c + 1), by omega⟩)
        have hEq1 : (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩ : Fin q) = ⟨r, hr⟩ :=
          Fin.ext hdm'.1
        have hEq2 : (⟨m - 1 - (nextIdx hqm_pos t).val % (m - 1), by omega⟩ : Fin m) =
            ⟨m - 1 - (c + 1), by omega⟩ := by
          apply Fin.ext
          show m - 1 - (nextIdx hqm_pos t).val % (m - 1) = m - 1 - (c + 1)
          rw [hdm'.2]
        have hEq3 : nextIdx hm_pos ⟨m - 1 - (c + 1), by omega⟩ = ⟨m - 1 - c, by omega⟩ := by
          apply Fin.ext
          show (m - 1 - (c + 1) + 1) % m = m - 1 - c
          rw [show m - 1 - (c + 1) + 1 = m - 1 - c by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hEq1, hEq2]
        rw [hEq3] at hStep
        exact hStep
    · -- Case 1b: end of row r (c = m - 2)
      have hc_eq : c = m - 2 := by omega
      by_cases hr1 : r + 1 < q
      · -- Vertical bridge from row r to row r + 1
        have hnext_eq : (nextIdx hqm_pos t).val = (r + 1) * (m - 1) + 0 := by
          have h1 : (r + 1) * (m - 1) = r * (m - 1) + (m - 1) := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hreg' : (nextIdx hqm_pos t).val < q * (m - 1) := by
          have := pair_lt_mul_rev hr1 hm1
          omega
        have hdm' := mul_add_div_mod_unique hm1 hm1 hnext_eq
        unfold prismWalk
        rw [dif_pos hreg, dif_pos hreg']
        dsimp only
        by_cases hpar : r % 2 = 0
        · have hpar' : ¬ ((nextIdx hqm_pos t).val / (m - 1) % 2 = 0) := by rw [hdm'.1]; omega
          rw [if_pos hpar, if_neg hpar']
          show Adj (⟨r, hr⟩, ⟨c + 1, by omega⟩)
            (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩,
             ⟨m - 1 - (nextIdx hqm_pos t).val % (m - 1), by omega⟩)
          have hEq1 : (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩ : Fin q) =
              ⟨r + 1, hr1⟩ := Fin.ext hdm'.1
          have hEq2 : (⟨c + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
            apply Fin.ext; show c + 1 = m - 1; omega
          have hEq3 : (⟨m - 1 - (nextIdx hqm_pos t).val % (m - 1), by omega⟩ : Fin m) =
              ⟨m - 1, by omega⟩ := by
            apply Fin.ext
            show m - 1 - (nextIdx hqm_pos t).val % (m - 1) = m - 1
            rw [hdm'.2]; omega
          rw [hEq1, hEq2, hEq3]
          exact hBridge ⟨r, hr⟩ hr1 ⟨m - 1, by omega⟩
        · have hpar' : (nextIdx hqm_pos t).val / (m - 1) % 2 = 0 := by rw [hdm'.1]; omega
          rw [if_neg hpar, if_pos hpar']
          show Adj (⟨r, hr⟩, ⟨m - 1 - c, by omega⟩)
            (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩,
             ⟨(nextIdx hqm_pos t).val % (m - 1) + 1, by omega⟩)
          have hEq1 : (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩ : Fin q) =
              ⟨r + 1, hr1⟩ := Fin.ext hdm'.1
          have hEq2 : (⟨m - 1 - c, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
            apply Fin.ext; show m - 1 - c = 1; omega
          have hEq3 : (⟨(nextIdx hqm_pos t).val % (m - 1) + 1, by omega⟩ : Fin m) =
              ⟨1, by omega⟩ := by
            apply Fin.ext
            show (nextIdx hqm_pos t).val % (m - 1) + 1 = 1
            rw [hdm'.2]
          rw [hEq1, hEq2, hEq3]
          exact hBridge ⟨r, hr⟩ hr1 ⟨1, by omega⟩
      · -- Boundary Region 1 → Region 2: row r = q - 1 steps onto column 0
        have hr_eq : r = q - 1 := by omega
        have hnext_eq : (nextIdx hqm_pos t).val = q * (m - 1) := by
          have h1 : (r + 1) * (m - 1) = r * (m - 1) + (m - 1) := by rw [Nat.add_mul, Nat.one_mul]
          have h2 : r + 1 = q := by omega
          rw [h2] at h1
          omega
        have hreg' : ¬ ((nextIdx hqm_pos t).val < q * (m - 1)) := by omega
        unfold prismWalk
        rw [dif_pos hreg, dif_neg hreg']
        dsimp only
        have hRow : (⟨q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)), by omega⟩ : Fin q) = ⟨r, hr⟩ := by
          apply Fin.ext; show q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)) = r; omega
        by_cases hpar : r % 2 = 0
        · rw [if_pos hpar]
          show Adj (⟨r, hr⟩, ⟨c + 1, by omega⟩)
            (⟨q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)), by omega⟩, ⟨0, hm_pos⟩)
          rw [hRow]
          have hStep := hCycle ⟨r, hr⟩ ⟨m - 1, by omega⟩
          have hEq1 : (⟨c + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
            apply Fin.ext; show c + 1 = m - 1; omega
          have hEq2 : nextIdx hm_pos ⟨m - 1, by omega⟩ = ⟨0, hm_pos⟩ := by
            apply Fin.ext
            show (m - 1 + 1) % m = 0
            rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [hEq1]
          rw [hEq2] at hStep
          exact hStep
        · rw [if_neg hpar]
          show Adj (⟨r, hr⟩, ⟨m - 1 - c, by omega⟩)
            (⟨q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)), by omega⟩, ⟨0, hm_pos⟩)
          rw [hRow]
          have hStep := hSymm _ _ (hCycle ⟨r, hr⟩ ⟨0, hm_pos⟩)
          have hEq1 : (⟨m - 1 - c, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
            apply Fin.ext; show m - 1 - c = 1; omega
          have hEq2 : nextIdx hm_pos ⟨0, hm_pos⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext
            show (0 + 1) % m = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [hEq1]
          rw [hEq2] at hStep
          exact hStep
  · -- Region 2: return highway on column 0
    let d := t.val - q * (m - 1)
    have hd : d < q := by have := t.isLt; omega
    by_cases hd1 : d + 1 < q
    · -- Internal return highway step: (q - 1 - d, 0) → (q - 2 - d, 0)
      have ht1_lt : t.val + 1 < q * m := by omega
      have hnext_val : (nextIdx hqm_pos t).val = t.val + 1 := Nat.mod_eq_of_lt ht1_lt
      have hreg' : ¬ ((nextIdx hqm_pos t).val < q * (m - 1)) := by omega
      unfold prismWalk
      rw [dif_neg hreg, dif_neg hreg']
      dsimp only
      show Adj (⟨q - 1 - d, by omega⟩, ⟨0, hm_pos⟩)
        (⟨q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)), by omega⟩, ⟨0, hm_pos⟩)
      have hStep := hSymm _ _ (hBridge ⟨q - 2 - d, by omega⟩ (show q - 2 - d + 1 < q by omega) ⟨0, hm_pos⟩)
      have hEq1 : (⟨q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)), by omega⟩ : Fin q) =
          ⟨q - 2 - d, by omega⟩ := by
        apply Fin.ext; show q - 1 - ((nextIdx hqm_pos t).val - q * (m - 1)) = q - 2 - d; omega
      have hEq2 : (⟨q - 2 - d + 1, by omega⟩ : Fin q) = ⟨q - 1 - d, by omega⟩ := by
        apply Fin.ext; show q - 2 - d + 1 = q - 1 - d; omega
      rw [hEq1]
      rw [hEq2] at hStep
      exact hStep
    · -- Closing wraparound: (0, 0) → (0, 1)
      have hd_eq : d = q - 1 := by omega
      have ht1_eq : t.val + 1 = q * m := by omega
      have hnext_val : (nextIdx hqm_pos t).val = 0 := by
        show (t.val + 1) % (q * m) = 0
        rw [ht1_eq, Nat.mod_self]
      have hreg' : (nextIdx hqm_pos t).val < q * (m - 1) := by
        have hpos : 0 < q * (m - 1) := mul_pos_nat hq_pos hm1
        omega
      unfold prismWalk
      rw [dif_neg hreg, dif_pos hreg']
      dsimp only
      have hpar' : (nextIdx hqm_pos t).val / (m - 1) % 2 = 0 := by rw [hnext_val, Nat.zero_div]
      rw [if_pos hpar']
      show Adj (⟨q - 1 - d, by omega⟩, ⟨0, hm_pos⟩)
        (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩,
         ⟨(nextIdx hqm_pos t).val % (m - 1) + 1, by have := Nat.mod_lt (nextIdx hqm_pos t).val hm1; omega⟩)
      have hStep := hCycle ⟨0, hq_pos⟩ ⟨0, hm_pos⟩
      have hEq0 : (⟨q - 1 - d, by omega⟩ : Fin q) = ⟨0, hq_pos⟩ := by
        apply Fin.ext; show q - 1 - d = 0; omega
      have hEq1 : (⟨(nextIdx hqm_pos t).val / (m - 1), div_lt_of_lt_mul_left hm1 hreg'⟩ : Fin q) =
          ⟨0, hq_pos⟩ := by
        apply Fin.ext; show (nextIdx hqm_pos t).val / (m - 1) = 0; rw [hnext_val, Nat.zero_div]
      have hEq2 : (⟨(nextIdx hqm_pos t).val % (m - 1) + 1, by have := Nat.mod_lt (nextIdx hqm_pos t).val hm1; omega⟩ : Fin m) =
          nextIdx hm_pos ⟨0, hm_pos⟩ := by
        apply Fin.ext
        show (nextIdx hqm_pos t).val % (m - 1) + 1 = (0 + 1) % m
        rw [hnext_val, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hEq0, hEq1, hEq2]
      exact hStep

/-- Lemma 2.7 (2-Factor Spanning-Path Splice Lemma with Arbitrary Fiber Twists):
    Given q ≥ 2 vertex-disjoint m-cycles (m ≥ 3) linked along a spanning path
    0 → 1 → ... → q-1 by parallel bridge matchings with arbitrary twists β_i ∈ Fin m,
    the twisted snake-and-return walk of length q·m is an explicit Hamiltonian cycle. -/
theorem lemma2_7_two_factor_splice {q m : Nat} (hq : 2 ≤ q) (hm : 3 ≤ m)
    (Adj : Fin q × Fin m → Fin q × Fin m → Prop)
    (hSymm : ∀ x y, Adj x y → Adj y x)
    (hCycle : ∀ (i : Fin q) (j : Fin m), Adj (i, j) (i, nextIdx (by omega : 0 < m) j))
    (β : Fin q → Fin m)
    (hBridge : ∀ (i : Fin q) (hi : i.val + 1 < q) (j : Fin m),
      Adj (i, j) (⟨i.val + 1, hi⟩, ⟨(j.val + (β i).val) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∃ C : Fin (q * m) → Fin q × Fin m,
      IsBijection C ∧
      ∀ t : Fin (q * m),
        Adj (C t) (C (nextIdx (mul_pos_nat (by omega) (by omega)) t)) := by
  have hq_pos : 0 < q := by omega
  have hm_pos : 0 < m := by omega
  let twist : Fin q × Fin m → Fin q × Fin m := fun p =>
    (p.1, ⟨(p.2.val + cumTwist hq_pos β p.1.val) % m, Nat.mod_lt _ hm_pos⟩)
  let untwist : Fin q × Fin m → Fin q × Fin m := fun p =>
    (p.1, ⟨(p.2.val + m - cumTwist hq_pos β p.1.val % m) % m, Nat.mod_lt _ hm_pos⟩)
  have hTwistBij : IsBijection twist := by
    apply bij_of_inv twist untwist
    · intro ⟨i, j⟩
      apply Prod.ext
      · rfl
      · apply Fin.ext
        show (((j.val + cumTwist hq_pos β i.val) % m + m - cumTwist hq_pos β i.val % m) % m) = j.val
        let c := cumTwist hq_pos β i.val
        have hc_lt : c % m < m := Nat.mod_lt c hm_pos
        have hj_lt : j.val < m := j.isLt
        have h1 : (j.val + c) % m = (j.val + c % m) % m := (add_mod_right_eq j.val c m).symm
        rw [h1]
        by_cases hlt : j.val + c % m < m
        · rw [Nat.mod_eq_of_lt hlt]
          have hsub : j.val + c % m + m - c % m = j.val + m := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        · have hsub1 : j.val + c % m - m < m := by omega
          have hdec : j.val + c % m = (j.val + c % m - m) + m := by omega
          rw [hdec, Nat.add_mod_right, Nat.mod_eq_of_lt hsub1]
          have hsub2 : j.val + c % m - m + m - c % m = j.val := by omega
          rw [hsub2, Nat.mod_eq_of_lt hj_lt]
    · intro ⟨i, j⟩
      apply Prod.ext
      · rfl
      · apply Fin.ext
        show (((j.val + m - cumTwist hq_pos β i.val % m) % m + cumTwist hq_pos β i.val) % m) = j.val
        let c := cumTwist hq_pos β i.val
        have hc_lt : c % m < m := Nat.mod_lt c hm_pos
        calc ((j.val + m - c % m) % m + c) % m
            = ((j.val + m - c % m) + c) % m := add_mod_left_eq _ _ _
          _ = ((j.val + m - c % m) + c % m) % m := (add_mod_right_eq _ _ _).symm
          _ = (j.val + m) % m := by congr 1; omega
          _ = j.val % m := Nat.add_mod_right j.val m
          _ = j.val := Nat.mod_eq_of_lt j.isLt
  let Adj' : Fin q × Fin m → Fin q × Fin m → Prop := fun x y => Adj (twist x) (twist y)
  have hSymm' : ∀ x y, Adj' x y → Adj' y x := fun _ _ h => hSymm _ _ h
  have hCycle' : ∀ (i : Fin q) (j : Fin m), Adj' (i, j) (i, nextIdx hm_pos j) := by
    intro i j
    have hStep := hCycle i ⟨(j.val + cumTwist hq_pos β i.val) % m, Nat.mod_lt _ hm_pos⟩
    have hEq : nextIdx hm_pos ⟨(j.val + cumTwist hq_pos β i.val) % m, Nat.mod_lt _ hm_pos⟩ =
        ⟨((nextIdx hm_pos j).val + cumTwist hq_pos β i.val) % m, Nat.mod_lt _ hm_pos⟩ := by
      apply Fin.ext
      show ((j.val + cumTwist hq_pos β i.val) % m + 1) % m = ((j.val + 1) % m + cumTwist hq_pos β i.val) % m
      rw [add_mod_left_eq, add_mod_left_eq]
      congr 1; omega
    rw [hEq] at hStep
    exact hStep
  have hBridge' : ∀ (i : Fin q) (hi : i.val + 1 < q) (j : Fin m),
      Adj' (i, j) (⟨i.val + 1, hi⟩, j) := by
    intro i hi j
    have hStep := hBridge i hi ⟨(j.val + cumTwist hq_pos β i.val) % m, Nat.mod_lt _ hm_pos⟩
    have hEq : (⟨((j.val + cumTwist hq_pos β i.val) % m + (β i).val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
        ⟨(j.val + cumTwist hq_pos β (i.val + 1)) % m, Nat.mod_lt _ hm_pos⟩ := by
      apply Fin.ext
      have hcum : cumTwist hq_pos β (i.val + 1) = (cumTwist hq_pos β i.val + (β i).val) % m := by
        have hdef : cumTwist hq_pos β (i.val + 1) =
            (cumTwist hq_pos β i.val + (β ⟨i.val % q, Nat.mod_lt _ hq_pos⟩).val) % m := rfl
        have hmod : (⟨i.val % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [hdef, hmod]
      show ((j.val + cumTwist hq_pos β i.val) % m + (β i).val) % m = (j.val + cumTwist hq_pos β (i.val + 1)) % m
      rw [hcum, add_mod_left_eq, add_mod_right_eq, Nat.add_assoc]
    rw [hEq] at hStep
    exact hStep
  refine ⟨fun t => twist (prismWalk hq hm t), bij_comp (prismWalk_bij hq hm) hTwistBij, ?_⟩
  exact prismWalk_adj hq hm Adj' hSymm' hCycle' hBridge'

/-- Lifted height recursion along an alternating merge cycle K = (e_0, f_0, ..., e_{R-1}, f_{R-1}). -/
def liftedHeight (z0 : Int) (wtE wtF : Nat → Int) : Nat → Int
  | 0 => z0
  | k + 1 => liftedHeight z0 wtE wtF k - wtE k + wtF k

/-- Exact alternating voltage sum ∑_{i < k} (wt(f_i) - wt(e_i)) in ℤ. -/
def altVoltageSum (wtE wtF : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => altVoltageSum wtE wtF k + (wtF k - wtE k)

theorem liftedHeight_eq_add (z0 : Int) (wtE wtF : Nat → Int) (k : Nat) :
    liftedHeight z0 wtE wtF k = z0 + altVoltageSum wtE wtF k := by
  induction k with
  | zero =>
    show z0 = z0 + 0
    omega
  | succ k' ih =>
    show liftedHeight z0 wtE wtF k' - wtE k' + wtF k' =
      z0 + (altVoltageSum wtE wtF k' + (wtF k' - wtE k'))
    omega

/-- Theorem 4a (Zero-Voltage Closure Identity):
    If ∑_{i=0}^{R-1} (wt(f_i) - wt(e_i)) ≡ 0 (mod m_Z), then walking the R alternating
    bridge/deleted-edge steps returns to the exact starting height z_0 (mod m_Z). -/
theorem theorem4a_zero_voltage_closure (R : Nat) (mZ z0 : Int) (wtE wtF : Nat → Int)
    (hZero : altVoltageSum wtE wtF R % mZ = 0) :
    liftedHeight z0 wtE wtF R % mZ = z0 % mZ := by
  rw [liftedHeight_eq_add, Int.add_emod, hZero, Int.add_zero, Int.emod_emod]

/-- Total vertex count of s disjoint variable-length cycles L(0), ..., L(s-1). -/
def varTotalLen : (s : Nat) → (Fin s → Nat) → Nat
  | 0, _ => 0
  | k + 1, L => varTotalLen k (fun i => L ⟨i.val, by omega⟩) + L ⟨k, by omega⟩

theorem varTotalLen_pos : ∀ {s : Nat} (_hs : 0 < s) (L : Fin s → Nat) (_hL : ∀ i, 0 < L i),
    0 < varTotalLen s L
  | 0, hs, _, _ => by omega
  | k + 1, _, L, hL => by
    have hlast : 0 < L ⟨k, by omega⟩ := hL ⟨k, by omega⟩
    show 0 < varTotalLen k (fun i => L ⟨i.val, by omega⟩) + L ⟨k, by omega⟩
    omega

/-- Lift a variable-length index from Fin k to Fin (k + 1). -/
def liftVarIdx {k : Nat} {L : Fin (k + 1) → Nat}
    (p : (i : Fin k) × Fin (L ⟨i.val, by omega⟩)) : (i : Fin (k + 1)) × Fin (L i) :=
  ⟨⟨p.1.val, by omega⟩, p.2⟩

/-- Encode (cycle i, position j) into Fin (varTotalLen s L). -/
def encodeVar : (s : Nat) → (L : Fin s → Nat) → ((i : Fin s) × Fin (L i)) → Fin (varTotalLen s L)
  | 0, _, ⟨i, _⟩ => False.elim (by have := i.isLt; omega)
  | k + 1, L, ⟨i, j⟩ =>
    let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
    if hi : i.val = k then
      have hj : j.val < L ⟨k, by omega⟩ := by
        have hEq : i = ⟨k, by omega⟩ := Fin.ext hi
        calc j.val < L i := j.isLt
          _ = L ⟨k, by omega⟩ := congrArg L hEq
      ⟨varTotalLen k L' + j.val, by show varTotalLen k L' + j.val < varTotalLen k L' + L ⟨k, by omega⟩; omega⟩
    else
      have hlt : i.val < k := by have := i.isLt; omega
      let res := encodeVar k L' ⟨⟨i.val, hlt⟩, j⟩
      ⟨res.val, by have := res.isLt; show res.val < varTotalLen k L' + L ⟨k, by omega⟩; omega⟩

/-- Decode t : Fin (varTotalLen s L) into (cycle i, position j). -/
def decodeVar : (s : Nat) → (L : Fin s → Nat) → Fin (varTotalLen s L) → ((i : Fin s) × Fin (L i))
  | 0, _, t => False.elim (by have := t.isLt; unfold varTotalLen at this; omega)
  | k + 1, L, t =>
    let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
    if ht : t.val < varTotalLen k L' then
      liftVarIdx (decodeVar k L' ⟨t.val, ht⟩)
    else
      have hrem : t.val - varTotalLen k L' < L ⟨k, by omega⟩ := by
        have hlt : t.val < varTotalLen k L' + L ⟨k, by omega⟩ := t.isLt
        omega
      ⟨⟨k, by omega⟩, ⟨t.val - varTotalLen k L', hrem⟩⟩

theorem decodeVar_encodeVar : ∀ (s : Nat) (L : Fin s → Nat) (p : (i : Fin s) × Fin (L i)),
    decodeVar s L (encodeVar s L p) = p
  | 0, _, ⟨i, _⟩ => False.elim (by have := i.isLt; omega)
  | k + 1, L, ⟨⟨iv, ilt⟩, j⟩ => by
    by_cases hi : iv = k
    · subst iv
      let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
      unfold encodeVar
      dsimp only
      rw [dif_pos rfl]
      unfold decodeVar
      dsimp only
      have hge : ¬ (varTotalLen k L' + j.val < varTotalLen k L') := by omega
      rw [dif_neg hge]
      apply congrArg (Sigma.mk (⟨k, ilt⟩ : Fin (k + 1)))
      apply Fin.ext
      show varTotalLen k L' + j.val - varTotalLen k L' = j.val
      omega
    · let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
      have hlt : iv < k := by omega
      unfold encodeVar
      dsimp only
      rw [dif_neg hi]
      let res := encodeVar k L' ⟨⟨iv, hlt⟩, j⟩
      unfold decodeVar
      dsimp only
      rw [dif_pos res.isLt]
      have ih := decodeVar_encodeVar k L' ⟨⟨iv, hlt⟩, j⟩
      change liftVarIdx (decodeVar k L' res) = ⟨⟨iv, ilt⟩, j⟩
      rw [ih]
      rfl

theorem encodeVar_decodeVar : ∀ (s : Nat) (L : Fin s → Nat) (t : Fin (varTotalLen s L)),
    encodeVar s L (decodeVar s L t) = t
  | 0, _, t => False.elim (by have := t.isLt; unfold varTotalLen at this; omega)
  | k + 1, L, t => by
    let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
    unfold decodeVar
    dsimp only
    by_cases ht : t.val < varTotalLen k L'
    · rw [dif_pos ht]
      let p := decodeVar k L' ⟨t.val, ht⟩
      have hp_lt : p.1.val < k := p.1.isLt
      have hne : p.1.val ≠ k := by omega
      unfold liftVarIdx encodeVar
      dsimp only
      rw [dif_neg hne]
      have hp_eq : (⟨⟨p.1.val, hp_lt⟩, p.2⟩ : (i : Fin k) × Fin (L' i)) = p := rfl
      have ih := encodeVar_decodeVar k L' ⟨t.val, ht⟩
      apply Fin.ext
      show (encodeVar k L' ⟨⟨p.1.val, hp_lt⟩, p.2⟩).val = t.val
      rw [hp_eq]
      exact congrArg Fin.val ih
    · rw [dif_neg ht]
      unfold encodeVar
      dsimp only
      rw [dif_pos rfl]
      apply Fin.ext
      show varTotalLen k L' + (t.val - varTotalLen k L') = t.val
      omega

theorem decodeVar_zero : ∀ {s : Nat} (hs : 0 < s) (L : Fin s → Nat) (hL : ∀ i, 0 < L i),
    decodeVar s L ⟨0, varTotalLen_pos hs L hL⟩ = ⟨⟨0, hs⟩, ⟨0, hL ⟨0, hs⟩⟩⟩
  | 0, hs, _, _ => by omega
  | k + 1, hs, L, hL => by
    let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
    unfold decodeVar
    dsimp only
    cases k with
    | zero =>
      have h0 : ¬ (0 < varTotalLen 0 L') := by unfold varTotalLen; omega
      rw [dif_neg h0]
      rfl
    | succ k' =>
      have hpos : 0 < varTotalLen (k' + 1) L' :=
        varTotalLen_pos (by omega) L' (fun x => hL ⟨x.val, by omega⟩)
      rw [dif_pos hpos]
      have ih := decodeVar_zero (by omega : 0 < k' + 1) L' (fun x => hL ⟨x.val, by omega⟩)
      rw [ih]
      rfl

theorem decodeVar_last : ∀ {s : Nat} (hs : 0 < s) (L : Fin s → Nat) (hL : ∀ i, 0 < L i),
    decodeVar s L ⟨varTotalLen s L - 1, by have := varTotalLen_pos hs L hL; omega⟩ =
      ⟨⟨s - 1, by omega⟩, ⟨L ⟨s - 1, by omega⟩ - 1, by have := hL ⟨s - 1, by omega⟩; omega⟩⟩
  | 0, hs, _, _ => by omega
  | k + 1, _, L, hL => by
    let L' : Fin k → Nat := fun x => L ⟨x.val, by omega⟩
    have hlast : 0 < L ⟨k, by omega⟩ := hL ⟨k, by omega⟩
    unfold decodeVar
    dsimp only
    have hge : ¬ (varTotalLen (k + 1) L - 1 < varTotalLen k L') := by
      show ¬ (varTotalLen k L' + L ⟨k, by omega⟩ - 1 < varTotalLen k L')
      omega
    rw [dif_neg hge]
    apply congrArg (Sigma.mk (⟨k, by omega⟩ : Fin (k + 1)))
    apply Fin.ext
    show varTotalLen k L' + L ⟨k, by omega⟩ - 1 - varTotalLen k L' = L ⟨k, by omega⟩ - 1
    omega

theorem decodeVar_succ : ∀ {s : Nat} (L : Fin s → Nat) (hL : ∀ i, 0 < L i)
    (t : Fin (varTotalLen s L)) (ht1 : t.val + 1 < varTotalLen s L),
    (∀ hj : (decodeVar s L t).2.val + 1 < L (decodeVar s L t).1,
      decodeVar s L ⟨t.val + 1, ht1⟩ = ⟨(decodeVar s L t).1, ⟨(decodeVar s L t).2.val + 1, hj⟩⟩) ∧
    (∀ (_hj : ¬ ((decodeVar s L t).2.val + 1 < L (decodeVar s L t).1)),
      ∃ hi : (decodeVar s L t).1.val + 1 < s,
        decodeVar s L ⟨t.val + 1, ht1⟩ = ⟨⟨(decodeVar s L t).1.val + 1, hi⟩, ⟨0, hL ⟨(decodeVar s L t).1.val + 1, hi⟩⟩⟩)
  | 0, _, _, t, _ => False.elim (by have := t.isLt; unfold varTotalLen at this; omega)
  | 1, L, _, t, ht1 => by
    let L' : Fin 0 → Nat := fun x => L ⟨x.val, by omega⟩
    have h0 : ¬ (t.val < varTotalLen 0 L') := by unfold varTotalLen; omega
    have h1 : ¬ (t.val + 1 < varTotalLen 0 L') := by unfold varTotalLen; omega
    have hd0 : decodeVar 1 L t = ⟨⟨0, by omega⟩, ⟨t.val, by have : t.val < 0 + L ⟨0, by omega⟩ := t.isLt; omega⟩⟩ := by
      unfold decodeVar; dsimp only; rw [dif_neg h0]
      apply congrArg (Sigma.mk (⟨0, by omega⟩ : Fin 1)); apply Fin.ext
      show t.val - varTotalLen 0 L' = t.val; unfold varTotalLen; omega
    have hd1 : decodeVar 1 L ⟨t.val + 1, ht1⟩ = ⟨⟨0, by omega⟩, ⟨t.val + 1, by have : t.val + 1 < 0 + L ⟨0, by omega⟩ := ht1; omega⟩⟩ := by
      unfold decodeVar; dsimp only; rw [dif_neg h1]
      apply congrArg (Sigma.mk (⟨0, by omega⟩ : Fin 1)); apply Fin.ext
      show t.val + 1 - varTotalLen 0 L' = t.val + 1; unfold varTotalLen; omega
    rw [hd0, hd1]
    constructor
    · intro _; rfl
    · intro hj; exfalso; have : t.val + 1 < 0 + L ⟨0, by omega⟩ := ht1; dsimp only at hj; omega
  | k' + 2, L, hL, t, ht1 => by
    let L' : Fin (k' + 1) → Nat := fun x => L ⟨x.val, by omega⟩
    have hL' : ∀ x : Fin (k' + 1), 0 < L' x := fun x => hL ⟨x.val, by omega⟩
    by_cases hlt1 : t.val + 1 < varTotalLen (k' + 1) L'
    · have hlt0 : t.val < varTotalLen (k' + 1) L' := by omega
      have ih := decodeVar_succ L' hL' ⟨t.val, hlt0⟩ hlt1
      have hd0 : decodeVar (k' + 2) L t = liftVarIdx (decodeVar (k' + 1) L' ⟨t.val, hlt0⟩) := by
        unfold decodeVar; dsimp only; rw [dif_pos hlt0]; rfl
      have hd1 : decodeVar (k' + 2) L ⟨t.val + 1, ht1⟩ = liftVarIdx (decodeVar (k' + 1) L' ⟨t.val + 1, hlt1⟩) := by
        unfold decodeVar; dsimp only; rw [dif_pos hlt1]; rfl
      rw [hd0, hd1]
      constructor
      · intro hj
        have hstep := ih.1 hj
        rw [hstep]
        rfl
      · intro hj
        obtain ⟨hi, hstep⟩ := ih.2 hj
        refine ⟨show (liftVarIdx (decodeVar (k' + 1) L' ⟨t.val, hlt0⟩)).1.val + 1 < k' + 2 by dsimp only [liftVarIdx]; omega, ?_⟩
        rw [hstep]
        rfl
    · by_cases hlt0 : t.val < varTotalLen (k' + 1) L'
      · -- Crossing boundary t = varTotalLen (k' + 1) L' - 1 → t + 1 = varTotalLen (k' + 1) L'
        have ht_eq : t.val = varTotalLen (k' + 1) L' - 1 := by omega
        have hd0 : decodeVar (k' + 2) L t =
            ⟨⟨k', by omega⟩, ⟨L ⟨k', by omega⟩ - 1, by have := hL ⟨k', by omega⟩; omega⟩⟩ := by
          unfold decodeVar; dsimp only; rw [dif_pos hlt0]
          have hfin : (⟨t.val, hlt0⟩ : Fin (varTotalLen (k' + 1) L')) =
              ⟨varTotalLen (k' + 1) L' - 1, by have := varTotalLen_pos (by omega : 0 < k' + 1) L' hL'; omega⟩ :=
            Fin.ext ht_eq
          rw [hfin, decodeVar_last (by omega : 0 < k' + 1) L' hL']
          rfl
        have hd1 : decodeVar (k' + 2) L ⟨t.val + 1, ht1⟩ = ⟨⟨k' + 1, by omega⟩, ⟨0, hL ⟨k' + 1, by omega⟩⟩⟩ := by
          unfold decodeVar; dsimp only; rw [dif_neg hlt1]
          apply congrArg (Sigma.mk (⟨k' + 1, by omega⟩ : Fin (k' + 2)))
          apply Fin.ext
          show t.val + 1 - varTotalLen (k' + 1) L' = 0
          omega
        rw [hd0, hd1]
        constructor
        · intro hj
          exfalso
          have := hL ⟨k', by omega⟩
          dsimp only at hj
          omega
        · intro _hj
          exact ⟨show k' + 1 < k' + 2 by omega, rfl⟩
      · -- Both t and t + 1 lie inside the final cycle k' + 1
        have hd0 : decodeVar (k' + 2) L t =
            ⟨⟨k' + 1, by omega⟩, ⟨t.val - varTotalLen (k' + 1) L', by have : t.val < varTotalLen (k' + 1) L' + L ⟨k' + 1, by omega⟩ := t.isLt; omega⟩⟩ := by
          unfold decodeVar; dsimp only; rw [dif_neg hlt0]
        have hd1 : decodeVar (k' + 2) L ⟨t.val + 1, ht1⟩ =
            ⟨⟨k' + 1, by omega⟩, ⟨t.val + 1 - varTotalLen (k' + 1) L', by have : t.val + 1 < varTotalLen (k' + 1) L' + L ⟨k' + 1, by omega⟩ := ht1; omega⟩⟩ := by
          unfold decodeVar; dsimp only; rw [dif_neg hlt1]
        rw [hd0, hd1]
        constructor
        · intro hj
          apply congrArg (Sigma.mk (⟨k' + 1, by omega⟩ : Fin (k' + 2)))
          apply Fin.ext
          show t.val + 1 - varTotalLen (k' + 1) L' = t.val - varTotalLen (k' + 1) L' + 1
          omega
        · intro hj
          exfalso
          have hlt' : t.val + 1 < varTotalLen (k' + 1) L' + L ⟨k' + 1, by omega⟩ := ht1
          dsimp only at hj
          omega

theorem sigma_zero_eq {s : Nat} {L : Fin s → Nat} (hL : ∀ i, 0 < L i)
    {a b : Fin s} (h : a = b) :
    (⟨a, ⟨0, hL a⟩⟩ : (i : Fin s) × Fin (L i)) = ⟨b, ⟨0, hL b⟩⟩ := by
  cases h; rfl

/-- Theorem 4b (Variable-Length s-Cycle Concatenation):
    Given s ≥ 1 disjoint paths P_0, ..., P_{s-1} of positive lengths L_0, ..., L_{s-1}
    (arising from deleting one edge from each of s lifted cycles in a 2-factor) linked
    cyclically by bridge edges P(i, L_i - 1) ~ P((i+1) mod s, 0), their concatenation
    is a Hamiltonian cycle of exact length ∑_{i=0}^{s-1} L_i. -/
theorem theorem4b_var_cycle_concat
    {V : Type} {s : Nat} (hs : 0 < s)
    (L : Fin s → Nat) (hL : ∀ i, 0 < L i)
    (Adj : V → V → Prop)
    (P : ((i : Fin s) × Fin (L i)) → V)
    (hPartBij : IsBijection P)
    (hInternal : ∀ (i : Fin s) (j : Fin (L i)) (hj : j.val + 1 < L i),
      Adj (P ⟨i, j⟩) (P ⟨i, ⟨j.val + 1, hj⟩⟩))
    (hBridge : ∀ (i : Fin s),
      Adj (P ⟨i, ⟨L i - 1, by have := hL i; omega⟩⟩) (P ⟨nextIdx hs i, ⟨0, hL (nextIdx hs i)⟩⟩)) :
    ∃ C : Fin (varTotalLen s L) → V,
      IsBijection C ∧
      ∀ t : Fin (varTotalLen s L),
        Adj (C t) (C (nextIdx (varTotalLen_pos hs L hL) t)) := by
  have hTotPos : 0 < varTotalLen s L := varTotalLen_pos hs L hL
  have hDecBij : IsBijection (decodeVar s L) :=
    bij_of_inv (decodeVar s L) (encodeVar s L) (encodeVar_decodeVar s L) (decodeVar_encodeVar s L)
  refine ⟨fun t => P (decodeVar s L t), bij_comp hDecBij hPartBij, ?_⟩
  intro t
  dsimp only
  by_cases ht1 : t.val + 1 < varTotalLen s L
  · have hnext : nextIdx hTotPos t = ⟨t.val + 1, ht1⟩ :=
      Fin.ext (Nat.mod_eq_of_lt ht1)
    rw [hnext]
    have hsucc := decodeVar_succ L hL t ht1
    by_cases hj : (decodeVar s L t).2.val + 1 < L (decodeVar s L t).1
    · rw [hsucc.1 hj]
      exact hInternal (decodeVar s L t).1 (decodeVar s L t).2 hj
    · obtain ⟨hi, hstep⟩ := hsucc.2 hj
      rw [hstep]
      have hlast : (decodeVar s L t).2 = ⟨L (decodeVar s L t).1 - 1, by have := hL (decodeVar s L t).1; omega⟩ := by
        apply Fin.ext
        show (decodeVar s L t).2.val = L (decodeVar s L t).1 - 1
        have := (decodeVar s L t).2.isLt
        omega
      have hnext_i : nextIdx hs (decodeVar s L t).1 = ⟨(decodeVar s L t).1.val + 1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      have hb := hBridge (decodeVar s L t).1
      have hP1 : P (decodeVar s L t) =
          P ⟨(decodeVar s L t).1, ⟨L (decodeVar s L t).1 - 1, by have := hL (decodeVar s L t).1; omega⟩⟩ :=
        congrArg P (congrArg (Sigma.mk (decodeVar s L t).1) hlast)
      rw [hP1]
      have hP2 : P ⟨⟨(decodeVar s L t).1.val + 1, hi⟩, ⟨0, hL ⟨(decodeVar s L t).1.val + 1, hi⟩⟩⟩ =
          P ⟨nextIdx hs (decodeVar s L t).1, ⟨0, hL (nextIdx hs (decodeVar s L t).1)⟩⟩ :=
        congrArg P (sigma_zero_eq hL hnext_i.symm)
      rw [hP2]
      exact hb
  · -- Closing wraparound: t = varTotalLen s L - 1 → 0
    have ht_eq : t = ⟨varTotalLen s L - 1, by omega⟩ := by
      apply Fin.ext; show t.val = varTotalLen s L - 1; have := t.isLt; omega
    have hnext : nextIdx hTotPos t = ⟨0, hTotPos⟩ := by
      apply Fin.ext
      show (t.val + 1) % varTotalLen s L = 0
      have : t.val + 1 = varTotalLen s L := by have := t.isLt; omega
      rw [this, Nat.mod_self]
    rw [hnext, ht_eq, decodeVar_last hs L hL, decodeVar_zero hs L hL]
    have hnext_s : nextIdx hs ⟨s - 1, by omega⟩ = ⟨0, hs⟩ := by
      apply Fin.ext
      show (s - 1 + 1) % s = 0
      rw [show s - 1 + 1 = s by omega, Nat.mod_self]
    have hb := hBridge ⟨s - 1, by omega⟩
    have hP2 : P ⟨⟨0, hs⟩, ⟨0, hL ⟨0, hs⟩⟩⟩ =
        P ⟨nextIdx hs ⟨s - 1, by omega⟩, ⟨0, hL (nextIdx hs ⟨s - 1, by omega⟩)⟩⟩ :=
      congrArg P (sigma_zero_eq hL hnext_s.symm)
    rw [hP2]
    exact hb

/-- Forward cyclic arc distance from x to y on the oriented circle Fin L. -/
def circleArcLen {L : Nat} (x y : Fin L) : Nat :=
  (y.val + L - x.val) % L

/-- Lemma 4c (Circle 2-Cut Topological Invariance):
    Any two distinct positions a ≠ b on an oriented circle Fin L (L ≥ 2) partition
    the circle into two complementary positive-length arcs summing to L, and every
    other vertex x ∉ {a, b} lies exclusively in the open arc a → b or the open arc b → a. -/
theorem lemma4c_circle_two_cut_order {L : Nat} (_hL : 2 ≤ L) (a b : Fin L) (hab : a ≠ b) :
    0 < circleArcLen a b ∧
    0 < circleArcLen b a ∧
    circleArcLen a b + circleArcLen b a = L ∧
    ∀ x : Fin L, x ≠ a → x ≠ b →
      (circleArcLen a x < circleArcLen a b ∨ circleArcLen a b < circleArcLen a x) := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hmod_ab : circleArcLen a b = if a.val < b.val then b.val - a.val else b.val + L - a.val := by
    unfold circleArcLen
    by_cases hlt : a.val < b.val
    · rw [if_pos hlt]
      have h1 : b.val + L - a.val = (b.val - a.val) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hlt]
      exact Nat.mod_eq_of_lt (by omega)
  have hmod_ba : circleArcLen b a = if b.val < a.val then a.val - b.val else a.val + L - b.val := by
    unfold circleArcLen
    by_cases hlt : b.val < a.val
    · rw [if_pos hlt]
      have h1 : a.val + L - b.val = (a.val - b.val) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hlt]
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmod_ab]; by_cases hlt : a.val < b.val <;> (try rw [if_pos hlt]) <;> (try rw [if_neg hlt]) <;> omega
  · rw [hmod_ba]; by_cases hlt : b.val < a.val <;> (try rw [if_pos hlt]) <;> (try rw [if_neg hlt]) <;> omega
  · rw [hmod_ab, hmod_ba]
    by_cases hlt : a.val < b.val
    · have hgt : ¬ (b.val < a.val) := by omega
      rw [if_pos hlt, if_neg hgt]; omega
    · have hgt : b.val < a.val := by omega
      rw [if_neg hlt, if_pos hgt]; omega
  · intro x hxa hxb
    have hx := x.isLt
    have hneq_x : circleArcLen a x ≠ circleArcLen a b := by
      intro heq
      have hmod_ax : circleArcLen a x = if a.val < x.val then x.val - a.val else x.val + L - a.val := by
        unfold circleArcLen
        by_cases hlt : a.val < x.val
        · rw [if_pos hlt]
          have h1 : x.val + L - a.val = (x.val - a.val) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hlt]
          have hnx : x.val ≠ a.val := fun h => hxa (Fin.ext h)
          exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_ax, hmod_ab] at heq
      have hnx : x.val ≠ a.val := fun h => hxa (Fin.ext h)
      have hnxb : x.val ≠ b.val := fun h => hxb (Fin.ext h)
      by_cases h1 : a.val < x.val <;> by_cases h2 : a.val < b.val
      · rw [if_pos h1, if_pos h2] at heq; omega
      · rw [if_pos h1, if_neg h2] at heq; omega
      · rw [if_neg h1, if_pos h2] at heq; omega
      · rw [if_neg h1, if_neg h2] at heq; omega
    exact Nat.lt_or_gt_of_ne hneq_x

-- ============================================================================
-- Section 7: Theorem 5.1 — SNF Full-Rank Mod p Criterion &
--            Theorem C 4-Case Completeness
-- ============================================================================

theorem int_mul_emod_left (a b p : Int) : ((a % p) * b) % p = (a * b) % p := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem int_mul_emod_right (a b p : Int) : (a * (b % p)) % p = (a * b) % p := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- Finite integer sum ∑_{i : Fin n} f(i). -/
def intSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f => intSum k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

theorem intSum_congr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → intSum n f = intSum n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    show intSum k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩ =
      intSum k (fun i => g ⟨i.val, by omega⟩) + g ⟨k, by omega⟩
    rw [intSum_congr (fun i => h ⟨i.val, by omega⟩), h ⟨k, by omega⟩]

theorem intSum_zero : ∀ (n : Nat), intSum n (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by
    show intSum k (fun _ => 0) + 0 = 0
    rw [intSum_zero k, Int.add_zero]

theorem intSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    intSum n (fun i => f i + g i) = intSum n f + intSum n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show intSum k (fun i => f ⟨i.val, by omega⟩ + g ⟨i.val, by omega⟩) + (f ⟨k, by omega⟩ + g ⟨k, by omega⟩) =
      (intSum k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩) +
      (intSum k (fun i => g ⟨i.val, by omega⟩) + g ⟨k, by omega⟩)
    rw [intSum_add (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

theorem intSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    c * intSum n f = intSum n (fun i => c * f i)
  | 0, c, _ => Int.mul_zero c
  | k + 1, c, f => by
    show c * (intSum k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩) =
      intSum k (fun i => c * f ⟨i.val, by omega⟩) + c * f ⟨k, by omega⟩
    rw [Int.mul_add, intSum_mul_left c (fun i => f ⟨i.val, by omega⟩)]

theorem intSum_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    intSum n f * c = intSum n (fun i => f i * c)
  | 0, _, c => Int.zero_mul c
  | k + 1, f, c => by
    show (intSum k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩) * c =
      intSum k (fun i => f ⟨i.val, by omega⟩ * c) + f ⟨k, by omega⟩ * c
    rw [Int.add_mul, intSum_mul_right (fun i => f ⟨i.val, by omega⟩) c]

theorem intSum_swap : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    intSum m (fun i => intSum n (fun j => f i j)) =
    intSum n (fun j => intSum m (fun i => f i j))
  | 0, n, _ => (intSum_zero n).symm
  | k + 1, n, f => by
    show intSum k (fun i => intSum n (fun j => f ⟨i.val, by omega⟩ j)) +
        intSum n (fun j => f ⟨k, by omega⟩ j) =
      intSum n (fun j => intSum k (fun i => f ⟨i.val, by omega⟩ j) + f ⟨k, by omega⟩ j)
    rw [intSum_swap (fun i j => f ⟨i.val, by omega⟩ j), ← intSum_add]

theorem intSum_mod_zero : ∀ {n : Nat} {p : Int} (f : Fin n → Int),
    (∀ i, f i % p = 0) → intSum n f % p = 0
  | 0, p, _, _ => Int.zero_emod p
  | k + 1, p, f, h => by
    show (intSum k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩) % p = 0
    rw [Int.add_emod, intSum_mod_zero (fun i => f ⟨i.val, by omega⟩) (fun i => h ⟨i.val, by omega⟩),
        h ⟨k, by omega⟩, Int.add_zero, Int.zero_emod]

theorem intSum_delta : ∀ {n : Nat} (i : Fin n) (c : Int),
    intSum n (fun j => if j = i then c else 0) = c
  | 0, i, _ => False.elim (by have := i.isLt; omega)
  | k + 1, i, c => by
    show intSum k (fun j => if (⟨j.val, by omega⟩ : Fin (k + 1)) = i then c else 0) +
      (if (⟨k, by omega⟩ : Fin (k + 1)) = i then c else 0) = c
    by_cases hik : i.val = k
    · have hi_eq : (⟨k, by omega⟩ : Fin (k + 1)) = i := Fin.ext hik.symm
      rw [if_pos hi_eq]
      have hzero : intSum k (fun j => if (⟨j.val, by omega⟩ : Fin (k + 1)) = i then c else 0) = 0 := by
        have hc : intSum k (fun j => if (⟨j.val, by omega⟩ : Fin (k + 1)) = i then c else 0) =
            intSum k (fun _ => 0) := by
          apply intSum_congr
          intro j
          have hne : (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ i := fun h => by
            have : j.val = i.val := congrArg Fin.val h; have := j.isLt; omega
          rw [if_neg hne]
        rw [hc, intSum_zero k]
      rw [hzero, Int.zero_add]
    · have hi_lt : i.val < k := by have := i.isLt; omega
      have hne_k : (⟨k, by omega⟩ : Fin (k + 1)) ≠ i := fun h => by
        have : k = i.val := congrArg Fin.val h; omega
      rw [if_neg hne_k, Int.add_zero]
      let i' : Fin k := ⟨i.val, hi_lt⟩
      have hcongr : intSum k (fun j => if (⟨j.val, by omega⟩ : Fin (k + 1)) = i then c else 0) =
          intSum k (fun j => if j = i' then c else 0) := by
        apply intSum_congr
        intro j
        by_cases hj : j = i'
        · have hj' : (⟨j.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext (show j.val = i.val from congrArg Fin.val hj)
          rw [if_pos hj', if_pos hj]
        · have hj' : (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ i := fun h => by
            have hv : j.val = i.val := congrArg Fin.val h
            exact hj (Fin.ext hv)
          rw [if_neg hj', if_neg hj]
      rw [hcongr, intSum_delta i' c]

/-- Theorem 5.1a (SNF Full-Rank Mod p Criterion):
    Given an integer winding matrix W (t × r, r ≤ t) with integer matrices U, V, Vinv
    such that V · Vinv = I_r and (U · W · V)_{i, l} = d_i · δ_{i, l} where each d_i is
    invertible mod p (∃ u_i, u_i · d_i ≡ 1 (mod p)), then for EVERY α ∈ ℤ^r not identically
    0 (mod p), there exists a row k < t with (W · α)_k ≢ 0 (mod p). -/
theorem theorem5_1_snf_full_rank_mod_p
    {t r : Nat} (hr : r ≤ t) (p : Int)
    (W : Fin t → Fin r → Int)
    (U : Fin t → Fin t → Int)
    (V Vinv : Fin r → Fin r → Int)
    (d u : Fin r → Int)
    (hVVinv : ∀ j l : Fin r, intSum r (fun i => V j i * Vinv i l) = if j = l then 1 else 0)
    (hSNF : ∀ (i l : Fin r),
      intSum t (fun k => U ⟨i.val, by have := i.isLt; omega⟩ k * intSum r (fun j => W k j * V j l)) =
        if i = l then d i else 0)
    (hCoprime : ∀ i : Fin r, (u i * d i) % p = 1 % p)
    (α : Fin r → Int)
    (hAlphaNonZero : ∃ j : Fin r, α j % p ≠ 0) :
    ∃ k : Fin t, intSum r (fun j => W k j * α j) % p ≠ 0 := by
  by_cases hEx : ∃ k : Fin t, intSum r (fun j => W k j * α j) % p ≠ 0
  · exact hEx
  · exfalso
    have hAllZero : ∀ k : Fin t, intSum r (fun j => W k j * α j) % p = 0 := by
      intro k
      by_cases hk : intSum r (fun j => W k j * α j) % p = 0
      · exact hk
      · exact False.elim (hEx ⟨k, hk⟩)
    let γ : Fin r → Int := fun l => intSum r (fun m => Vinv l m * α m)
    have hAlphaEq : ∀ j : Fin r, α j = intSum r (fun l => V j l * γ l) := by
      intro j
      have hCalc : intSum r (fun l => V j l * γ l) = α j := by
        calc intSum r (fun l => V j l * γ l)
            = intSum r (fun l => intSum r (fun m => V j l * (Vinv l m * α m))) := by
                apply intSum_congr; intro l; exact intSum_mul_left (V j l) _
          _ = intSum r (fun m => intSum r (fun l => V j l * (Vinv l m * α m))) :=
                intSum_swap _
          _ = intSum r (fun m => intSum r (fun l => (V j l * Vinv l m) * α m)) := by
                apply intSum_congr; intro m; apply intSum_congr; intro l; exact (Int.mul_assoc _ _ _).symm
          _ = intSum r (fun m => intSum r (fun l => V j l * Vinv l m) * α m) := by
                apply intSum_congr; intro m; exact (intSum_mul_right _ (α m)).symm
          _ = intSum r (fun m => (if j = m then 1 else 0) * α m) := by
                apply intSum_congr; intro m; rw [hVVinv j m]
          _ = intSum r (fun m => if m = j then α j else 0) := by
                apply intSum_congr; intro m
                by_cases hm : m = j
                · rw [if_pos hm.symm, if_pos hm, Int.one_mul, hm]
                · have hm' : j ≠ m := fun h => hm h.symm
                  rw [if_neg hm', if_neg hm, Int.zero_mul]
          _ = α j := intSum_delta j (α j)
      exact hCalc.symm
    have hGammaZero : ∀ i : Fin r, γ i % p = 0 := by
      intro i
      have hi_lt : i.val < t := by have := i.isLt; omega
      have hUW_zero : intSum t (fun k => U ⟨i.val, hi_lt⟩ k * intSum r (fun j => W k j * α j)) % p = 0 := by
        apply intSum_mod_zero
        intro k
        calc (U ⟨i.val, hi_lt⟩ k * intSum r (fun j => W k j * α j)) % p
            = (U ⟨i.val, hi_lt⟩ k * (intSum r (fun j => W k j * α j) % p)) % p := (int_mul_emod_right _ _ p).symm
          _ = (U ⟨i.val, hi_lt⟩ k * 0) % p := by rw [hAllZero k]
          _ = 0 % p := by rw [Int.mul_zero]
          _ = 0 := Int.zero_emod p
      have hUW_eq : intSum t (fun k => U ⟨i.val, hi_lt⟩ k * intSum r (fun j => W k j * α j)) = d i * γ i := by
        have hInner : ∀ k : Fin t,
            intSum r (fun j => W k j * α j) =
              intSum r (fun l => intSum r (fun j => W k j * V j l) * γ l) := by
          intro k
          calc intSum r (fun j => W k j * α j)
              = intSum r (fun j => W k j * intSum r (fun l => V j l * γ l)) := by
                  apply intSum_congr; intro j; rw [hAlphaEq j]
            _ = intSum r (fun j => intSum r (fun l => W k j * (V j l * γ l))) := by
                  apply intSum_congr; intro j; exact intSum_mul_left (W k j) _
            _ = intSum r (fun l => intSum r (fun j => W k j * (V j l * γ l))) := intSum_swap _
            _ = intSum r (fun l => intSum r (fun j => (W k j * V j l) * γ l)) := by
                  apply intSum_congr; intro l; apply intSum_congr; intro j; exact (Int.mul_assoc _ _ _).symm
            _ = intSum r (fun l => intSum r (fun j => W k j * V j l) * γ l) := by
                  apply intSum_congr; intro l; exact (intSum_mul_right _ (γ l)).symm
        calc intSum t (fun k => U ⟨i.val, hi_lt⟩ k * intSum r (fun j => W k j * α j))
            = intSum t (fun k => U ⟨i.val, hi_lt⟩ k * intSum r (fun l => intSum r (fun j => W k j * V j l) * γ l)) := by
                apply intSum_congr; intro k; rw [hInner k]
          _ = intSum t (fun k => intSum r (fun l => U ⟨i.val, hi_lt⟩ k * (intSum r (fun j => W k j * V j l) * γ l))) := by
                apply intSum_congr; intro k; exact intSum_mul_left (U ⟨i.val, hi_lt⟩ k) _
          _ = intSum r (fun l => intSum t (fun k => U ⟨i.val, hi_lt⟩ k * (intSum r (fun j => W k j * V j l) * γ l))) :=
                intSum_swap _
          _ = intSum r (fun l => intSum t (fun k => (U ⟨i.val, hi_lt⟩ k * intSum r (fun j => W k j * V j l)) * γ l)) := by
                apply intSum_congr; intro l; apply intSum_congr; intro k; exact (Int.mul_assoc _ _ _).symm
          _ = intSum r (fun l => intSum t (fun k => U ⟨i.val, hi_lt⟩ k * intSum r (fun j => W k j * V j l)) * γ l) := by
                apply intSum_congr; intro l; exact (intSum_mul_right _ (γ l)).symm
          _ = intSum r (fun l => (if i = l then d i else 0) * γ l) := by
                apply intSum_congr; intro l; rw [hSNF i l]
          _ = intSum r (fun l => if l = i then d i * γ i else 0) := by
                apply intSum_congr; intro l
                by_cases hl : l = i
                · rw [if_pos hl.symm, if_pos hl, hl]
                · have hl' : i ≠ l := fun h => hl h.symm
                  rw [if_neg hl', if_neg hl, Int.zero_mul]
          _ = d i * γ i := intSum_delta i (d i * γ i)
      have hDiagZero : (d i * γ i) % p = 0 := by rw [← hUW_eq]; exact hUW_zero
      calc γ i % p
          = (1 * γ i) % p := by rw [Int.one_mul]
        _ = ((1 % p) * γ i) % p := (int_mul_emod_left 1 (γ i) p).symm
        _ = (((u i * d i) % p) * γ i) % p := by rw [← hCoprime i]
        _ = ((u i * d i) * γ i) % p := int_mul_emod_left (u i * d i) (γ i) p
        _ = (u i * (d i * γ i)) % p := by rw [Int.mul_assoc]
        _ = (u i * ((d i * γ i) % p)) % p := (int_mul_emod_right (u i) (d i * γ i) p).symm
        _ = (u i * 0) % p := by rw [hDiagZero]
        _ = 0 % p := by rw [Int.mul_zero]
        _ = 0 := Int.zero_emod p
    obtain ⟨j₀, hj₀⟩ := hAlphaNonZero
    have hZeroJ0 : α j₀ % p = 0 := by
      rw [hAlphaEq j₀]
      apply intSum_mod_zero
      intro l
      calc (V j₀ l * γ l) % p
          = (V j₀ l * (γ l % p)) % p := (int_mul_emod_right _ _ p).symm
        _ = (V j₀ l * 0) % p := by rw [hGammaZero l]
        _ = 0 % p := by rw [Int.mul_zero]
        _ = 0 := Int.zero_emod p
    exact hj₀ hZeroJ0

/-- Helper: For odd p dividing m, if z ≡ -z (mod m) modulo p, then p ∣ z. -/
theorem odd_involution_lift_div_p {p m z : Nat} (hp1 : 1 < p) (hp_odd : p % 2 = 1)
    (hp_dvd : m % p = 0) (hz : z < m)
    (heq : z % p = ((m - z) % m) % p) : z % p = 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, Nat.zero_mod]
  · have hsub_lt : m - z < m := by omega
    rw [Nat.mod_eq_of_lt hsub_lt] at heq
    have hsum : (z % p + (m - z) % p) % p = 0 := by
      rw [← Nat.add_mod, show z + (m - z) = m by omega, hp_dvd]
    rw [← heq] at hsum
    have hr_lt : z % p < p := Nat.mod_lt z (by omega)
    by_cases hlt : z % p + z % p < p
    · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    · have hsub : z % p + z % p - p < p := by omega
      have hdec : z % p + z % p = (z % p + z % p - p) + p := by omega
      rw [hdec, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hsum
      omega

/-- Theorem 5.1b (Theorem C Four-Case Completeness):
    For any finite group Q, modulus m = p^k (p odd prime, p ∣ m), symmetric generating set
    S of Q × ℤ_m with S_unit ≠ ∅, and MSGS S0_bar ⊆ π_Q(S) \ {1}, AT LEAST ONE of the four
    cases of Theorem C holds — and in Case 3, every involution in S0_bar automatically has
    lift ≡ 0 (mod p) while at least one NON-involution in S0_bar has lift ≢ 0 (mod p). -/
theorem theorem5_1_cases_complete
    {q m p : Nat} (Q : FinGroup q) (hm : 0 < m)
    (hp1 : 1 < p) (hp_odd : p % 2 = 1) (hp_dvd : m % p = 0)
    (S : Fin q × Fin m → Prop)
    (hSym : ∀ (x : Fin q) (z : Fin m), S (x, z) →
      S (Q.inv x, ⟨(m - z.val) % m, Nat.mod_lt _ hm⟩))
    (hUnitNonEmpty : ∃ (x : Fin q) (z : Fin m), S (x, z) ∧ z.val % p ≠ 0)
    (S0_bar : Fin q → Prop) :
    -- Case 1: unit fiber generator (1, α) ∈ S_unit
    (∃ z : Fin m, S (Q.one, z) ∧ z.val % p ≠ 0) ∨
    -- Case 2a: redundant unit generator outside S0_bar & all lifts of S0_bar are 0 mod p
    ((∃ (x : Fin q) (z : Fin m), S (x, z) ∧ x ≠ Q.one ∧ ¬ S0_bar x ∧ z.val % p ≠ 0) ∧
     (∀ (x : Fin q) (z : Fin m), S0_bar x → S (x, z) → z.val % p = 0)) ∨
    -- Case 2b: non-injective lift mod p on S0_bar
    (∃ (x : Fin q) (z₁ z₂ : Fin m), S0_bar x ∧ S (x, z₁) ∧ S (x, z₂) ∧ z₁.val % p ≠ z₂.val % p) ∨
    -- Case 3: injective lift mod p on S0_bar, involutions lift to 0 mod p, ∃ non-involution with α ≢ 0 (mod p)
    ((∀ (x : Fin q) (z₁ z₂ : Fin m), S0_bar x → S (x, z₁) → S (x, z₂) → z₁.val % p = z₂.val % p) ∧
     (∀ (x : Fin q) (z : Fin m), S0_bar x → Q.inv x = x → S (x, z) → z.val % p = 0) ∧
     (∃ (x : Fin q) (z : Fin m), S0_bar x ∧ Q.inv x ≠ x ∧ S (x, z) ∧ z.val % p ≠ 0)) := by
  by_cases hC1 : ∃ z : Fin m, S (Q.one, z) ∧ z.val % p ≠ 0
  · exact Or.inl hC1
  · by_cases hC2a_all0 : ∀ (x : Fin q) (z : Fin m), S0_bar x → S (x, z) → z.val % p = 0
    · obtain ⟨x₀, z₀, hSx₀, hz₀⟩ := hUnitNonEmpty
      have hx₀_ne1 : x₀ ≠ Q.one := fun h => hC1 ⟨z₀, by rw [← h]; exact hSx₀, hz₀⟩
      have hx₀_notS0 : ¬ S0_bar x₀ := fun h => hz₀ (hC2a_all0 x₀ z₀ h hSx₀)
      exact Or.inr (Or.inl ⟨⟨x₀, z₀, hSx₀, hx₀_ne1, hx₀_notS0, hz₀⟩, hC2a_all0⟩)
    · by_cases hC2b : ∃ (x : Fin q) (z₁ z₂ : Fin m),
          S0_bar x ∧ S (x, z₁) ∧ S (x, z₂) ∧ z₁.val % p ≠ z₂.val % p
      · exact Or.inr (Or.inr (Or.inl hC2b))
      · -- Case 3
        have hInj : ∀ (x : Fin q) (z₁ z₂ : Fin m),
            S0_bar x → S (x, z₁) → S (x, z₂) → z₁.val % p = z₂.val % p := by
          intro x z₁ z₂ hx hz₁ hz₂
          by_cases heq : z₁.val % p = z₂.val % p
          · exact heq
          · exact False.elim (hC2b ⟨x, z₁, z₂, hx, hz₁, hz₂, heq⟩)
        have hInv0 : ∀ (x : Fin q) (z : Fin m), S0_bar x → Q.inv x = x → S (x, z) → z.val % p = 0 := by
          intro x z hx hinv hSz
          have hSneg : S (x, ⟨(m - z.val) % m, Nat.mod_lt _ hm⟩) := by
            have h := hSym x z hSz
            rw [hinv] at h
            exact h
          have heq := hInj x z ⟨(m - z.val) % m, Nat.mod_lt _ hm⟩ hx hSz hSneg
          exact odd_involution_lift_div_p hp1 hp_odd hp_dvd z.isLt heq
        have hExNonInv : ∃ (x : Fin q) (z : Fin m), S0_bar x ∧ Q.inv x ≠ x ∧ S (x, z) ∧ z.val % p ≠ 0 := by
          by_cases hEx : ∃ (x : Fin q) (z : Fin m), S0_bar x ∧ S (x, z) ∧ z.val % p ≠ 0
          · obtain ⟨x, z, hx, hSz, hnz⟩ := hEx
            have hni : Q.inv x ≠ x := fun hinv => hnz (hInv0 x z hx hinv hSz)
            exact ⟨x, z, hx, hni, hSz, hnz⟩
          · exfalso
            apply hC2a_all0
            intro x z hx hSz
            by_cases hz0 : z.val % p = 0
            · exact hz0
            · exact False.elim (hEx ⟨x, z, hx, hSz, hz0⟩)
        exact Or.inr (Or.inr (Or.inr ⟨hInj, hInv0, hExNonInv⟩))

-- ============================================================================
-- Section 8: Theorem 4.3 — Bridge Parity Cocycle Algebraic Identity &
--            Boustrophedon Product Closure
-- ============================================================================

/-- Minimal abstract commutative ring axioms for field-independent matrix algebra. -/
structure CommRingAlg (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ x, mul x one = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

namespace CommRingAlg

variable {F : Type} (R : CommRingAlg F)

theorem zero_add (x : F) : R.add R.zero x = x := by
  rw [R.add_comm, R.add_zero]

theorem neg_add (x : F) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

theorem add_mul (x y z : F) : R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm z x, R.mul_comm z y]

theorem mul_zero (x : F) : R.mul x R.zero = R.zero := by
  have h1 : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.mul_add, R.add_zero]
  calc R.mul x R.zero
      = R.add (R.mul x R.zero) R.zero := (R.add_zero _).symm
    _ = R.add (R.mul x R.zero) (R.add (R.mul x R.zero) (R.neg (R.mul x R.zero))) := by rw [R.add_neg]
    _ = R.add (R.add (R.mul x R.zero) (R.mul x R.zero)) (R.neg (R.mul x R.zero)) := (R.add_assoc _ _ _).symm
    _ = R.add (R.mul x R.zero) (R.neg (R.mul x R.zero)) := by rw [h1]
    _ = R.zero := R.add_neg _

theorem neg_unique {x y : F} (h : R.add x y = R.zero) : y = R.neg x := by
  calc y = R.add R.zero y := (R.zero_add y).symm
    _ = R.add (R.add (R.neg x) x) y := by rw [R.neg_add]
    _ = R.add (R.neg x) (R.add x y) := R.add_assoc _ _ _
    _ = R.add (R.neg x) R.zero := by rw [h]
    _ = R.neg x := R.add_zero _

theorem mul_neg (x y : F) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  apply R.neg_unique
  rw [← R.mul_add, R.add_neg, R.mul_zero]

theorem neg_mul (x y : F) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem neg_add_dist (x y : F) : R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply Eq.symm
  apply R.neg_unique
  calc R.add (R.add x y) (R.add (R.neg x) (R.neg y))
      = R.add (R.add x (R.neg x)) (R.add y (R.neg y)) := by
          rw [R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y), R.add_comm y (R.neg x),
              R.add_assoc (R.neg x) y (R.neg y), ← R.add_assoc]
    _ = R.add R.zero R.zero := by rw [R.add_neg, R.add_neg]
    _ = R.zero := R.add_zero _

theorem neg_neg (x : F) : R.neg (R.neg x) = x :=
  (R.neg_unique (R.neg_add x)).symm

theorem neg_one_mul (x : F) : R.mul (R.neg R.one) x = R.neg x := by
  rw [R.neg_mul, R.mul_comm R.one x, R.mul_one]

end CommRingAlg

/-- Multiplicative quadratic character η : F^× → {+1, -1} (encoded as false = +1, true = -1)
    in the q ≡ 1 (mod 4) regime where η(-1) = +1 (`false`). -/
structure QuadChar {F : Type} (R : CommRingAlg F) where
  IsUnit : F → Prop
  eta : F → Bool
  unit_one : IsUnit R.one
  unit_neg_one : IsUnit (R.neg R.one)
  unit_mul : ∀ x y, IsUnit x → IsUnit y → IsUnit (R.mul x y)
  eta_neg_one : eta (R.neg R.one) = false
  eta_mul : ∀ x y, IsUnit x → IsUnit y → eta (R.mul x y) = xor (eta x) (eta y)

theorem QuadChar.eta_one {F : Type} {R : CommRingAlg F} (χ : QuadChar R) :
    χ.eta R.one = false := by
  have h := χ.eta_mul R.one R.one χ.unit_one χ.unit_one
  rw [R.mul_one] at h
  cases hval : χ.eta R.one with
  | false => rfl
  | true => rw [hval] at h; cases h

/-- Theorem 4.3a (Bridge Parity Cocycle Algebraic Identity):
    Over any commutative ring R with quadratic character χ (satisfying η(-1) = +1),
    from the Borel bridge equation r(aα + bγ) + s₀ a⁻¹ γ = 0, det(w) = αδ - βγ = 1,
    and (2,2)-entry (a')⁻¹ = r a β + r b δ + s₀ a⁻¹ δ, we derive:
      (1) exact determinant identity γ · (a')⁻¹ = -(r · a), and
      (2) exact cocycle parity law η(a) ⊕ η(a') = η(γ) ⊕ η(r). -/
theorem theorem4_3a_bridge_cocycle_identity
    {F : Type} (R : CommRingAlg F) (χ : QuadChar R)
    (a a_inv b r s0 α β γ δ a' a'_inv : F)
    (hBridgeEq : R.add (R.mul r (R.add (R.mul a α) (R.mul b γ)))
                       (R.mul (R.mul s0 a_inv) γ) = R.zero)
    (hDet : R.add (R.mul α δ) (R.neg (R.mul β γ)) = R.one)
    (hEntry22 : a'_inv = R.add (R.add (R.mul (R.mul r a) β) (R.mul (R.mul r b) δ))
                               (R.mul (R.mul s0 a_inv) δ))
    (ha'_inv_mul : R.mul a' a'_inv = R.one)
    (hu_a : χ.IsUnit a) (hu_r : χ.IsUnit r) (hu_γ : χ.IsUnit γ)
    (hu_a' : χ.IsUnit a') (hu_a'_inv : χ.IsUnit a'_inv) :
    R.mul γ a'_inv = R.neg (R.mul r a) ∧
    xor (χ.eta a) (χ.eta a') = xor (χ.eta γ) (χ.eta r) := by
  -- Step 1: Extract (r*b*γ + s0*a_inv*γ) = -(r*a*α) from hBridgeEq
  have hElim : R.add (R.mul (R.mul r b) γ) (R.mul (R.mul s0 a_inv) γ) =
      R.neg (R.mul (R.mul r a) α) := by
    apply R.neg_unique
    calc R.add (R.mul (R.mul r a) α) (R.add (R.mul (R.mul r b) γ) (R.mul (R.mul s0 a_inv) γ))
        = R.add (R.add (R.mul (R.mul r a) α) (R.mul (R.mul r b) γ)) (R.mul (R.mul s0 a_inv) γ) :=
            (R.add_assoc _ _ _).symm
      _ = R.add (R.mul r (R.add (R.mul a α) (R.mul b γ))) (R.mul (R.mul s0 a_inv) γ) := by
            rw [R.mul_add, R.mul_assoc r a α, R.mul_assoc r b γ]
      _ = R.zero := hBridgeEq
  -- Step 2: Exact determinant identity γ * a'_inv = -(r * a)
  have hDetNeg : R.add (R.mul β γ) (R.neg (R.mul α δ)) = R.neg R.one := by
    calc R.add (R.mul β γ) (R.neg (R.mul α δ))
        = R.add (R.neg (R.mul α δ)) (R.neg (R.neg (R.mul β γ))) := by
            rw [R.neg_neg, R.add_comm]
      _ = R.neg (R.add (R.mul α δ) (R.neg (R.mul β γ))) := (R.neg_add_dist _ _).symm
      _ = R.neg R.one := by rw [hDet]
  have hMain : R.mul γ a'_inv = R.neg (R.mul r a) := by
    calc R.mul γ a'_inv
        = R.mul γ (R.add (R.mul (R.mul r a) β)
                   (R.add (R.mul (R.mul r b) δ) (R.mul (R.mul s0 a_inv) δ))) := by
            rw [hEntry22, R.add_assoc]
      _ = R.add (R.mul γ (R.mul (R.mul r a) β))
                (R.mul γ (R.add (R.mul (R.mul r b) δ) (R.mul (R.mul s0 a_inv) δ))) := R.mul_add _ _ _
      _ = R.add (R.mul (R.mul r a) (R.mul β γ))
                (R.mul (R.add (R.mul (R.mul r b) γ) (R.mul (R.mul s0 a_inv) γ)) δ) := by
            congr 1
            · rw [R.mul_comm γ _, R.mul_assoc (R.mul r a) β γ]
            · rw [R.mul_add, R.add_mul]
              congr 1
              · rw [R.mul_comm γ _, R.mul_assoc (R.mul r b) δ γ, R.mul_comm δ γ, ← R.mul_assoc]
              · rw [R.mul_comm γ _, R.mul_assoc (R.mul s0 a_inv) δ γ, R.mul_comm δ γ, ← R.mul_assoc]
      _ = R.add (R.mul (R.mul r a) (R.mul β γ))
                (R.mul (R.neg (R.mul (R.mul r a) α)) δ) := by rw [hElim]
      _ = R.add (R.mul (R.mul r a) (R.mul β γ))
                (R.mul (R.mul r a) (R.neg (R.mul α δ))) := by
            congr 1
            rw [R.neg_mul, R.mul_assoc (R.mul r a) α δ, ← R.mul_neg]
      _ = R.mul (R.mul r a) (R.add (R.mul β γ) (R.neg (R.mul α δ))) := (R.mul_add _ _ _).symm
      _ = R.mul (R.mul r a) (R.neg R.one) := by rw [hDetNeg]
      _ = R.neg (R.mul r a) := by rw [R.mul_comm, R.neg_one_mul]
  -- Step 3: Apply quadratic character η to deduce η(a) ⊕ η(a') = η(γ) ⊕ η(r)
  have hInvEta : χ.eta a'_inv = χ.eta a' := by
    have h1 := χ.eta_mul a' a'_inv hu_a' hu_a'_inv
    rw [ha'_inv_mul, χ.eta_one] at h1
    cases ha1 : χ.eta a' <;> cases ha2 : χ.eta a'_inv <;> rw [ha1, ha2] at h1 <;> first | rfl | cases h1
  have hEtaEq : xor (χ.eta γ) (χ.eta a'_inv) = xor (χ.eta r) (χ.eta a) := by
    have hL := χ.eta_mul γ a'_inv hu_γ hu_a'_inv
    have hR := χ.eta_mul (R.neg R.one) (R.mul r a) χ.unit_neg_one (χ.unit_mul r a hu_r hu_a)
    rw [R.neg_one_mul, χ.eta_neg_one, χ.eta_mul r a hu_r hu_a] at hR
    have hFalseXor : ∀ x : Bool, xor false x = x := by intro x; cases x <;> rfl
    rw [hFalseXor] at hR
    rw [← hL, hMain, hR]
  rw [hInvEta] at hEtaEq
  refine ⟨hMain, ?_⟩
  cases h1 : χ.eta a <;> cases h2 : χ.eta a' <;> cases h3 : χ.eta γ <;> cases h4 : χ.eta r <;>
    rw [h1, h2, h3, h4] at hEtaEq <;> first | rfl | cases hEtaEq

/-- Theorem 4.3b (Boustrophedon Cocycle Product Closure):
    Along an even-length cycle of m = 2t cosets where every step has η(r_i) = +1 (`false`),
    the cumulative XOR of ε_w(i) = η(γ) ⊕ η(r_i) over all 2t steps vanishes identically (`false`). -/
theorem theorem4_3b_boustrophedon_cocycle_trivial
    (t : Nat) (etaGamma : Bool) (etaR : Nat → Bool)
    (hBoustro : ∀ i, i < 2 * t → etaR i = false) :
    xorPrefix (fun i => xor etaGamma (etaR i)) (2 * t) = false := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hprev : xorPrefix (fun i => xor etaGamma (etaR i)) (2 * k) = false :=
      ih (fun i hi => hBoustro i (by omega))
    have h0 : etaR (2 * k) = false := hBoustro (2 * k) (by omega)
    have h1 : etaR (2 * k + 1) = false := hBoustro (2 * k + 1) (by omega)
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep]
    show xor (xor (xorPrefix (fun i => xor etaGamma (etaR i)) (2 * k))
                  (xor etaGamma (etaR (2 * k))))
             (xor etaGamma (etaR (2 * k + 1))) = false
    rw [hprev, h0, h1]
    cases etaGamma <;> rfl

/-- Corollary 4.3c (End-to-End Bipartite Boustrophedon Closure):
    Combining Theorem 4.3b with Lemma 3b directly discharges `hCocycleTrivial` and proves
    that the return entry into coset C_0 has opposite color to v_0 for every bridge w. -/
theorem theorem4_3c_bipartite_boustrophedon_closure
    (t : Nat) (ht : 0 < t) (etaGamma : Bool) (etaR : Nat → Bool)
    (hBoustro : ∀ i, i < 2 * t → etaR i = false)
    (c_u c_v : Nat → Bool)
    (hBridgeProp : ∀ i, i < 2 * t → c_u (i + 1) = xor (c_v i) (xor etaGamma (etaR i)))
    (hFiberFlip : ∀ i, 0 < i → i < 2 * t → c_v i = !(c_u i)) :
    c_u (2 * t) = !(c_v 0) :=
  lemma3b_bipartite_parity_closure (2 * t) ⟨t, rfl, ht⟩
    (fun i => xor etaGamma (etaR i))
    (theorem4_3b_boustrophedon_cocycle_trivial t etaGamma etaR hBoustro)
    c_u c_v hBridgeProp hFiberFlip

end LovaszLifting
