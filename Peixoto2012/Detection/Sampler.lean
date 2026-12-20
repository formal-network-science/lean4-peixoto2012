module

public import Peixoto2012.External.Taylor1981.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Sec. VI A: the sampler of the test networks

The samples of Sec. VI are drawn with a Metropolis-Hastings chain on the simple graphs with a
given degree sequence: at each step two edges are chosen at random and their end points swapped,
a move that makes a parallel edge or a self-loop is rejected, and a move from `G` to `G'` is
accepted with probability `min (1, p(G') / p(G))`. The paper states that, the probabilities being
nonzero, the chain fulfills detailed balance, is ergodic, and so samples `p` after equilibrium.

The proposal picks an ordered pair of distinct edges, each with an orientation, uniformly; the
target `p` is any positive function (the paper's
`p ∝ ∑_ij A_ij e_{b_i b_j}` is printed as a sum). -/

@[expose] public section

namespace Peixoto2012

open Finset Filter Topology External.Taylor1981

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simple graphs on `V` whose degrees are `k`. -/
def DegreeClass (k : V → ℕ) : Type _ :=
  {G : SimpleGraph V // ∀ i, Nat.card (G.neighborSet i) = k i}

noncomputable instance (k : V → ℕ) : Fintype (DegreeClass k) := by
  classical exact Subtype.fintype _

noncomputable instance (k : V → ℕ) : DecidableEq (DegreeClass k) := Classical.decEq _

/-- The proposals: ordered pairs of distinct edges `uv`, `xy` of `G`, with orientations, as
quadruples `(u, v, x, y)`. -/
noncomputable def proposals (G : SimpleGraph V) : Finset (V × V × V × V) := by
  classical exact {q | G.Adj q.1 q.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2)}

/-- The swap of the proposal `(u, v, x, y)` keeps the graph simple: `uy` and `xv` are not loops
and not edges of `G`. -/
def SwapValid (G : SimpleGraph V) (u v x y : V) : Prop :=
  u ≠ y ∧ x ≠ v ∧ ¬ G.Adj u y ∧ ¬ G.Adj x v

/-- The proposal kernel: the fraction of the proposals at `G` that swap it into `G'`, and, at
`G' = G`, of those that are rejected. -/
noncomputable def swapProposal (k : V → ℕ) (G G' : DegreeClass k) : ℝ := by
  classical exact
    ((#{q ∈ proposals G.1 | IsSwitching G.1 G'.1 q.1 q.2.1 q.2.2.1 q.2.2.2} : ℝ) +
        if G = G' then (#{q ∈ proposals G.1 | ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} : ℝ)
        else 0) / #(proposals G.1)

/-- The Metropolis-Hastings kernel with target `p`: a proposed move to `G' ≠ G` is accepted with
probability `min (1, p(G') / p(G))`. -/
noncomputable def mhKernel (k : V → ℕ) (p : DegreeClass k → ℝ) (G G' : DegreeClass k) : ℝ :=
  if G' = G then
    1 - ∑ H ∈ univ.erase G, swapProposal k G H * min 1 (p H / p G)
  else swapProposal k G G' * min 1 (p G' / p G)

/-! ### Finite Markov chains -/

section MarkovChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The powers of a nonnegative matrix are nonnegative. -/
private lemma mc_pow_nonneg (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : ι) :
    0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

/-- A path of `a` steps from `i` to `l` followed by `b` steps from `l` to `j` bounds the
`(a + b)`-step transition from below. -/
private lemma mc_pow_add_ge (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (a b : ℕ) (i l j : ι) :
    (M ^ a) i l * (M ^ b) l j ≤ (M ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact single_le_sum (f := fun l => (M ^ a) i l * (M ^ b) l j)
    (fun l _ => mul_nonneg (mc_pow_nonneg M hM a i l) (mc_pow_nonneg M hM b l j)) (mem_univ l)

/-- The powers of a stochastic matrix are stochastic. -/
private lemma mc_pow_row_sum (M : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, M i j = 1) (n : ℕ) (i : ι) :
    ∑ j, (M ^ n) i j = 1 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, ih, mul_one, hrow]

/-- A stationary vector is stationary for every power. -/
private lemma mc_stationary_pow (M : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ j, ∑ i, π i * M i j = π j) (n : ℕ) (j : ι) : ∑ i, π i * (M ^ n) i j = π j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, ih, hπ]

/-- An irreducible nonnegative matrix with closed walks of lengths `2` and `3` at one index has
a power with every entry positive. -/
private lemma mc_primitive (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hirr : ∀ i j, ∃ m, 0 < (M ^ m) i j) (i₀ : ι) (h2 : 0 < (M ^ 2) i₀ i₀)
    (h3 : 0 < (M ^ 3) i₀ i₀) : ∃ n, ∀ i j, 0 < (M ^ n) i j := by
  have hap : ∀ t, 0 < (M ^ (t + 2)) i₀ i₀ := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      obtain _ | _ | t := t
      · exact h2
      · exact h3
      · calc 0 < (M ^ (t + 2)) i₀ i₀ * (M ^ 2) i₀ i₀ := mul_pos (ih t (by omega)) h2
          _ ≤ (M ^ (t + 2 + 2)) i₀ i₀ := mc_pow_add_ge M hM _ _ _ _ _
  choose a ha using fun i => hirr i i₀
  choose b hb using fun j => hirr i₀ j
  refine ⟨∑ i, a i + ∑ j, b j + 2, fun i j => ?_⟩
  have hai : a i ≤ ∑ i, a i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hbj : b j ≤ ∑ j, b j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  obtain ⟨t, ht⟩ : ∃ t, ∑ i, a i + ∑ j, b j + 2 = a i + (t + 2 + b j) :=
    ⟨∑ i, a i - a i + (∑ j, b j - b j), by omega⟩
  rw [ht]
  calc 0 < (M ^ a i) i i₀ * ((M ^ (t + 2)) i₀ i₀ * (M ^ b j) i₀ j) :=
        mul_pos (ha i) (mul_pos (hap t) (hb j))
    _ ≤ (M ^ a i) i i₀ * (M ^ (t + 2 + b j)) i₀ j :=
        mul_le_mul_of_nonneg_left (mc_pow_add_ge M hM _ _ _ _ _) (mc_pow_nonneg M hM _ _ _)
    _ ≤ (M ^ (a i + (t + 2 + b j))) i j := mc_pow_add_ge M hM _ _ _ _ _

/-- A positive diagonal entry gives closed walks of lengths `2` and `3`. -/
private lemma mc_pow23_of_diag (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (i : ι)
    (h : 0 < M i i) : 0 < (M ^ 2) i i ∧ 0 < (M ^ 3) i i := by
  have h1 : 0 < (M ^ 1) i i := by rwa [pow_one]
  have h2 : 0 < (M ^ 2) i i := lt_of_lt_of_le (mul_pos h1 h1) (mc_pow_add_ge M hM 1 1 i i i)
  exact ⟨h2, lt_of_lt_of_le (mul_pos h2 h1) (mc_pow_add_ge M hM 2 1 i i i)⟩

/-- A triangle `i → j → l → i` with the return step `j → i` gives closed walks of lengths `2`
and `3`. -/
private lemma mc_pow23_of_triangle (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (i j l : ι)
    (hij : 0 < M i j) (hji : 0 < M j i) (hjl : 0 < M j l) (hli : 0 < M l i) :
    0 < (M ^ 2) i i ∧ 0 < (M ^ 3) i i := by
  have e : ∀ a b, M a b = (M ^ 1) a b := fun a b => by rw [pow_one]
  rw [e] at hij hji hjl hli
  have h2 : 0 < (M ^ 2) i l := lt_of_lt_of_le (mul_pos hij hjl) (mc_pow_add_ge M hM 1 1 i j l)
  exact ⟨lt_of_lt_of_le (mul_pos hij hji) (mc_pow_add_ge M hM 1 1 i j i),
    lt_of_lt_of_le (mul_pos h2 hli) (mc_pow_add_ge M hM 2 1 i l i)⟩

omit [DecidableEq ι] in
/-- The oscillation of a vector contracts under a stochastic matrix whose entries are at least
`δ`: by the factor `1 - |ι| δ`. -/
private lemma mc_osc_step (Q : Matrix ι ι ℝ) (δ : ℝ) (hQ : ∀ i j, δ ≤ Q i j)
    (hrow : ∀ i, ∑ j, Q i j = 1) (x : ι → ℝ) (D : ℝ) (hx : ∀ i j, x i - x j ≤ D) (i j : ι) :
    ∑ l, Q i l * x l - ∑ l, Q j l * x l ≤ (1 - Fintype.card ι * δ) * D := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min x
  have e : ∀ a, ∑ l, (Q a l - δ) * (x l - x l₀) =
      ∑ l, Q a l * x l - x l₀ * ∑ l, Q a l - δ * ∑ l, (x l - x l₀) := by
    intro a
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have key : ∑ l, Q i l * x l - ∑ l, Q j l * x l =
      ∑ l, (Q i l - δ) * (x l - x l₀) - ∑ l, (Q j l - δ) * (x l - x l₀) := by
    rw [e, e, hrow, hrow]
    ring
  have h1 : 0 ≤ ∑ l, (Q j l - δ) * (x l - x l₀) :=
    sum_nonneg fun l _ => mul_nonneg (sub_nonneg.2 (hQ j l)) (sub_nonneg.2 (hl₀ l))
  have h2 : ∑ l, (Q i l - δ) * (x l - x l₀) ≤ ∑ l, (Q i l - δ) * D :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hx l l₀) (sub_nonneg.2 (hQ i l))
  have h3 : ∑ l, (Q i l - δ) * D = (1 - Fintype.card ι * δ) * D := by
    rw [← sum_mul, sum_sub_distrib, hrow, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- A stochastic matrix with a power whose entries are all positive, and a stationary
distribution `π`: the `n`-step transition probabilities tend to `π` (Doeblin's argument: the
oscillation of each column contracts geometrically). -/
private lemma mc_tendsto_pow (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = 1) (N : ℕ) (hN : ∀ i j, 0 < (M ^ N) i j) (π : ι → ℝ)
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hπ : ∀ j, ∑ i, π i * M i j = π j) (i j : ι) :
    Tendsto (fun n => (M ^ n) i j) atTop (𝓝 (π j)) := by
  have : Nonempty ι := ⟨i⟩
  -- a power with positive exponent and positive entries
  have hN1 : ∀ a b, 0 < (M ^ (N + 1)) a b := by
    intro a b
    obtain ⟨l, hl⟩ : ∃ l, 0 < M a l := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have : ∑ l, M a l ≤ 0 := sum_nonpos fun l _ => h l
      linarith [hrow a]
    have e := mc_pow_add_ge M hM 1 N a l b
    rw [pow_one, add_comm] at e
    exact lt_of_lt_of_le (mul_pos hl (hN l b)) e
  obtain ⟨⟨i₀, l₀⟩, hmin⟩ := Finite.exists_min fun q : ι × ι => (M ^ (N + 1)) q.1 q.2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (M ^ (N + 1)) i₀ l₀ := ⟨_, rfl⟩
  have hδpos : 0 < δ := hδ ▸ hN1 i₀ l₀
  have hQδ : ∀ a b, δ ≤ (M ^ (N + 1)) a b := fun a b => hδ ▸ hmin (a, b)
  have hQrow : ∀ a, ∑ b, (M ^ (N + 1)) a b = 1 := mc_pow_row_sum M hrow (N + 1)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - Fintype.card ι * δ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have : ∑ b, δ ≤ ∑ b, (M ^ (N + 1)) i₀ b := sum_le_sum fun b _ => hQδ i₀ b
    rw [sum_const, card_univ, nsmul_eq_mul, hQrow] at this
    linarith
  have hc1 : c < 1 := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [hc]
    nlinarith
  -- the column `j`: one step averages it, `N + 1` steps contract its oscillation by `c`
  have hstep1 : ∀ n a, (M ^ (n + 1)) a j = ∑ l, M a l * (M ^ n) l j := by
    intro n a
    rw [pow_succ', Matrix.mul_apply]
  have hstepQ : ∀ n a, (M ^ (N + 1 + n)) a j = ∑ l, (M ^ (N + 1)) a l * (M ^ n) l j := by
    intro n a
    rw [pow_add, Matrix.mul_apply]
  have hosc1 : ∀ n a b, (M ^ n) a j - (M ^ n) b j ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro a b
      rw [hstep1, hstep1]
      have := mc_osc_step M 0 hM hrow (fun l => (M ^ n) l j) 1 ih a b
      simpa using this
  have hosc : ∀ m r a b,
      (M ^ ((N + 1) * m + r)) a j - (M ^ ((N + 1) * m + r)) b j ≤ c ^ m := by
    intro m
    induction m with
    | zero =>
      intro r a b
      simpa using hosc1 r a b
    | succ m ih =>
      intro r a b
      have e : (N + 1) * (m + 1) + r = N + 1 + ((N + 1) * m + r) := by ring
      rw [e, hstepQ, hstepQ]
      have := mc_osc_step _ δ hQδ hQrow _ _ (ih r) a b
      rw [← hc] at this
      rwa [pow_succ c m, mul_comm (c ^ m) c]
  have hbound : ∀ n, |(M ^ n) i j - π j| ≤ c ^ (n / (N + 1)) := by
    intro n
    have hosc' : ∀ a b, (M ^ n) a j - (M ^ n) b j ≤ c ^ (n / (N + 1)) := by
      have := hosc (n / (N + 1)) (n % (N + 1))
      rwa [Nat.div_add_mod] at this
    have hπn : ∑ l, π l * (M ^ n) l j = π j := mc_stationary_pow M π hπ n j
    have e1 : (M ^ n) i j - π j = ∑ l, π l * ((M ^ n) i j - (M ^ n) l j) := by
      rw [← hπn]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ1, one_mul]
    have e2 : π j - (M ^ n) i j = ∑ l, π l * ((M ^ n) l j - (M ^ n) i j) := by
      rw [← hπn]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ1, one_mul]
    have b1 : ∑ l, π l * ((M ^ n) i j - (M ^ n) l j) ≤ c ^ (n / (N + 1)) := by
      calc _ ≤ ∑ l, π l * c ^ (n / (N + 1)) :=
            sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hosc' i l) (hπ0 l)
        _ = _ := by rw [← sum_mul, hπ1, one_mul]
    have b2 : ∑ l, π l * ((M ^ n) l j - (M ^ n) i j) ≤ c ^ (n / (N + 1)) := by
      calc _ ≤ ∑ l, π l * c ^ (n / (N + 1)) :=
            sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hosc' l i) (hπ0 l)
        _ = _ := by rw [← sum_mul, hπ1, one_mul]
    rw [abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun n => c ^ (n / (N + 1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (Nat.tendsto_div_const_atTop (by omega))
  have hlo : Tendsto (fun n => π j - c ^ (n / (N + 1))) atTop (𝓝 (π j)) := by
    simpa using tendsto_const_nhds.sub hlim
  have hhi : Tendsto (fun n => π j + c ^ (n / (N + 1))) atTop (𝓝 (π j)) := by
    simpa using tendsto_const_nhds.add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
  · have := (abs_le.1 (hbound n)).1
    simp only
    linarith
  · have := (abs_le.1 (hbound n)).2
    simp only
    linarith

end MarkovChain

/-! ### The proposal kernel -/

section Kernel

variable {k : V → ℕ}

private lemma mem_proposals {G : SimpleGraph V} {q : V × V × V × V} :
    q ∈ proposals G ↔
      G.Adj q.1 q.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2) := by
  simp [proposals]

private lemma isSwitching_mem_proposals {G G' : SimpleGraph V} {u v x y : V}
    (h : IsSwitching G G' u v x y) : (u, v, x, y) ∈ proposals G :=
  mem_proposals.2 ⟨h.1, h.2.1, h.2.2.2.2.2.2.1⟩

omit [Fintype V] [DecidableEq V] in
/-- A switching stays in the degree class. -/
private lemma isSwitching_mem_class {G : DegreeClass k} {X : SimpleGraph V} {u v x y : V}
    (h : IsSwitching G.1 X u v x y) : ∀ i, Nat.card (X.neighborSet i) = k i := fun i => by
  rw [samp_isSwitching_card_neighborSet h]
  exact G.2 i

omit [DecidableEq V] in
open Classical in
/-- The number of oriented edges is the sum of the degrees. -/
private lemma card_darts (G : SimpleGraph V) :
    #({d | G.Adj d.1 d.2} : Finset (V × V)) = ∑ i, Nat.card (G.neighborSet i) := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  rfl

open Classical in
/-- The number of proposals is `D (D - 2)`, `D` the sum of the degrees: an oriented edge, then an
oriented edge on another edge. -/
private lemma card_proposals (G : SimpleGraph V) :
    #(proposals G) =
      (∑ i, Nat.card (G.neighborSet i)) * ((∑ i, Nat.card (G.neighborSet i)) - 2) := by
  set A : Finset (V × V) := {d | G.Adj d.1 d.2} with hA
  have h1 : proposals G = ((A ×ˢ A).filter fun d => s(d.1.1, d.1.2) ≠ s(d.2.1, d.2.2)).map
      (Equiv.prodAssoc V V (V × V)).toEmbedding := by
    ext ⟨u, v, x, y⟩
    simp [proposals, A, and_assoc]
  have h2 : ∀ d ∈ A, #(A.filter fun d' => s(d.1, d.2) ≠ s(d'.1, d'.2)) = #A - 2 := by
    rintro ⟨a, b⟩ hd
    have hab : G.Adj a b := by simpa [A] using hd
    have he : (A.filter fun d' => s(a, b) = s(d'.1, d'.2)) = {(a, b), (b, a)} := by
      ext ⟨a', b'⟩
      simp only [A, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hc : #({(a, b), (b, a)} : Finset (V × V)) = 2 := by
      rw [card_pair]
      simp [hab.ne]
    have := card_filter_add_card_filter_not (s := A) (fun d' => s(a, b) = s(d'.1, d'.2))
    rw [he, hc] at this
    simp only [ne_eq] at this ⊢
    omega
  rw [h1, card_map, card_filter, sum_product]
  rw [sum_congr rfl fun d hd => by rw [← card_filter, h2 d hd], sum_const, smul_eq_mul,
    hA, card_darts]

/-- Graphs with the same degrees have the same number of proposals. -/
private lemma card_proposals_eq (G G' : DegreeClass k) :
    #(proposals G.1) = #(proposals G'.1) := by
  rw [card_proposals, card_proposals]
  simp only [G.2, G'.2]

open Classical in
/-- Reversing the swaps: `(u, v, x, y)` switches `G` into `G'` exactly when `(u, y, x, v)`
switches `G'` into `G`. -/
private lemma card_switch_symm (G G' : SimpleGraph V) :
    #{q ∈ proposals G | IsSwitching G G' q.1 q.2.1 q.2.2.1 q.2.2.2} =
      #{q ∈ proposals G' | IsSwitching G' G q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  refine card_nbij' (fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1))
    (fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v, x, y⟩ hq
    simp only [coe_filter, Set.mem_ofPred_eq] at hq ⊢
    have h := samp_isSwitching_symm hq.2
    exact ⟨isSwitching_mem_proposals h, h⟩
  · rintro ⟨u, v, x, y⟩ hq
    simp only [coe_filter, Set.mem_ofPred_eq] at hq ⊢
    have h := samp_isSwitching_symm hq.2
    exact ⟨isSwitching_mem_proposals h, h⟩
  · rintro ⟨u, v, x, y⟩ _
    rfl
  · rintro ⟨u, v, x, y⟩ _
    rfl

open Classical in
/-- The proposals that switch `G` into the graphs of the class, and the rejected ones, are
disjoint sets of proposals. -/
private lemma card_switch_sum_le (G : DegreeClass k) :
    ∑ H : DegreeClass k, #{q ∈ proposals G.1 | IsSwitching G.1 H.1 q.1 q.2.1 q.2.2.1 q.2.2.2} +
      #{q ∈ proposals G.1 | ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} ≤ #(proposals G.1) := by
  rw [← card_biUnion]
  · calc _ ≤ #{q ∈ proposals G.1 | SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} +
          #{q ∈ proposals G.1 | ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} := by
          refine Nat.add_le_add_right (card_le_card fun q hq => ?_) _
          simp only [mem_biUnion, mem_univ, true_and, mem_filter] at hq ⊢
          obtain ⟨H, hq, h⟩ := hq
          exact ⟨hq, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      _ = _ := card_filter_add_card_filter_not _
  · intro H₁ _ H₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro q h₁ h₂
    simp only [mem_filter] at h₁ h₂
    exact hne (Subtype.ext (samp_isSwitching_unique h₁.2 h₂.2))

private lemma swapProposal_nonneg (G H : DegreeClass k) : 0 ≤ swapProposal k G H := by
  unfold swapProposal
  refine div_nonneg (add_nonneg (Nat.cast_nonneg _) ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

private lemma sum_swapProposal_le (G : DegreeClass k) : ∑ H, swapProposal k G H ≤ 1 := by
  classical
  have h := card_switch_sum_le G
  unfold swapProposal
  rw [← sum_div, sum_add_distrib, sum_ite_eq]
  simp only [mem_univ, ite_true]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- The rejected proposals stay on the diagonal. -/
private lemma swapProposal_le_mhKernel (p : DegreeClass k → ℝ) (G : DegreeClass k) :
    swapProposal k G G ≤ mhKernel k p G G := by
  have hsum := sum_swapProposal_le G
  rw [← add_sum_erase _ _ (mem_univ G)] at hsum
  have : ∑ H ∈ univ.erase G, swapProposal k G H * min 1 (p H / p G) ≤
      ∑ H ∈ univ.erase G, swapProposal k G H :=
    sum_le_sum fun H _ => mul_le_of_le_one_right (swapProposal_nonneg G H) (min_le_left _ _)
  rw [mhKernel, ite_eq_left rfl]
  linarith

/-- A switching is proposed and accepted with positive probability. -/
private lemma mhKernel_pos_of_isSwitching (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    {G H : DegreeClass k} {u v x y : V} (h : IsSwitching G.1 H.1 u v x y) :
    0 < mhKernel k p G H := by
  classical
  have hne : H ≠ G := fun e => samp_isSwitching_ne_self h (by rw [e])
  rw [mhKernel, ite_eq_right hne]
  refine mul_pos ?_ (lt_min one_pos (div_pos (hp H) (hp G)))
  unfold swapProposal
  rw [ite_eq_right (Ne.symm hne), add_zero]
  have h1 : 0 < #{q ∈ proposals G.1 | IsSwitching G.1 H.1 q.1 q.2.1 q.2.2.1 q.2.2.2} :=
    card_pos.2 ⟨_, mem_filter.2 ⟨isSwitching_mem_proposals h, h⟩⟩
  have h2 : 0 < #(proposals G.1) := card_pos.2 ⟨_, isSwitching_mem_proposals h⟩
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- A rejected proposal makes the diagonal entry positive. -/
private lemma mhKernel_diag_pos (p : DegreeClass k → ℝ) (G : DegreeClass k)
    (q : V × V × V × V) (hq : q ∈ proposals G.1)
    (hinv : ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2) : 0 < mhKernel k p G G := by
  classical
  refine lt_of_lt_of_le ?_ (swapProposal_le_mhKernel p G)
  unfold swapProposal
  rw [ite_eq_left rfl]
  have h1 : 0 < #{q ∈ proposals G.1 | ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} :=
    card_pos.2 ⟨q, mem_filter.2 ⟨hq, hinv⟩⟩
  have h2 : 0 < #(proposals G.1) := card_pos.2 ⟨q, hq⟩
  have h1' : (0 : ℝ) < #{q ∈ proposals G.1 | ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} := by
    exact_mod_cast h1
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h1') (by exact_mod_cast h2)

end Kernel

/-- The proposal is symmetric: a swap is undone by a swap. -/
theorem swapProposal_symm (k : V → ℕ) (G G' : DegreeClass k) :
    swapProposal k G G' = swapProposal k G' G := by
  by_cases hGG : G = G'
  · subst hGG
    rfl
  unfold swapProposal
  rw [ite_eq_right hGG, ite_eq_right (Ne.symm hGG), card_proposals_eq G G', card_switch_symm G.1 G'.1]

/-- The chain is a Markov chain: its kernel is nonnegative and its rows sum to `1`. -/
theorem mh_stochastic (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G) :
    (∀ G G', 0 ≤ mhKernel k p G G') ∧ ∀ G, ∑ G', mhKernel k p G G' = 1 := by
  refine ⟨fun G G' => ?_, fun G => ?_⟩
  · by_cases h : G' = G
    · subst h
      exact (swapProposal_nonneg G' G').trans (swapProposal_le_mhKernel p G')
    · rw [mhKernel, ite_eq_right h]
      exact mul_nonneg (swapProposal_nonneg G G')
        (le_min zero_le_one (div_nonneg (hp G').le (hp G).le))
  · have h : ∑ H ∈ univ.erase G, mhKernel k p G H =
        ∑ H ∈ univ.erase G, swapProposal k G H * min 1 (p H / p G) :=
      sum_congr rfl fun H hH => by rw [mhKernel, ite_eq_right (ne_of_mem_erase hH)]
    rw [← add_sum_erase _ _ (mem_univ G), h, mhKernel, ite_eq_left rfl]
    ring

/-- The chain fulfills detailed balance with respect to `p` (`claim:mh_detailed_balance`). -/
theorem mh_detailed_balance (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    (G G' : DegreeClass k) :
    p G * mhKernel k p G G' = p G' * mhKernel k p G' G := by
  by_cases h : G = G'
  · subst h
    rfl
  have key : ∀ a b : ℝ, 0 < a → a * min 1 (b / a) = min a b := by
    intro a b ha
    rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']
  rw [mhKernel, ite_eq_right (Ne.symm h), mhKernel, ite_eq_right h, swapProposal_symm k G G']
  calc p G * (swapProposal k G' G * min 1 (p G' / p G))
      = swapProposal k G' G * (p G * min 1 (p G' / p G)) := by ring
    _ = swapProposal k G' G * (p G' * min 1 (p G / p G')) := by
      rw [key _ _ (hp G), key _ _ (hp G'), min_comm]
    _ = p G' * (swapProposal k G' G * min 1 (p G / p G')) := by ring

/-- The class is reachable along switchings, each a positive entry of the kernel. -/
private lemma mh_reachable (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    (G : DegreeClass k) {H : SimpleGraph V} (h : Relation.ReflTransGen SwitchStep G.1 H) :
    ∃ hH : ∀ i, Nat.card (H.neighborSet i) = k i,
      ∃ m, 0 < (Matrix.of (mhKernel k p) ^ m) G ⟨H, hH⟩ := by
  have hM : ∀ G G', 0 ≤ Matrix.of (mhKernel k p) G G' := (mh_stochastic k p hp).1
  induction h with
  | refl =>
    refine ⟨G.2, 0, ?_⟩
    show 0 < (Matrix.of (mhKernel k p) ^ 0) G G
    simp
  | tail _ hstep ih =>
    obtain ⟨hb, m, hm⟩ := ih
    obtain ⟨u, v, x, y, hsw⟩ := hstep
    have hc := isSwitching_mem_class (G := ⟨_, hb⟩) hsw
    refine ⟨hc, m + 1, ?_⟩
    have e := mc_pow_add_ge _ hM m 1 G ⟨_, hb⟩ ⟨_, hc⟩
    rw [pow_one] at e
    exact lt_of_lt_of_le (mul_pos hm (mhKernel_pos_of_isSwitching p hp (G := ⟨_, hb⟩) hsw)) e

/-- The chain is ergodic (`claim:swap_ergodic`): some power of its kernel has every entry
positive (irreducible by the switching theorem of Taylor, and aperiodic).

Aperiodicity: if the class has two graphs, a first switching `(u, v, x, y)` leaves some graph
`G`. If `ux` or `vy` is an edge of `G`, two edges of `G` share a vertex and the proposal that
swaps them is rejected, so the diagonal entry at `G` is positive. Otherwise the switchings
`(u, v, x, y)` and `(u, v, y, x)` of `G` and the switching `(u, y, v, x)` between their results
form a triangle, a closed walk of length `3` next to the closed walk of length `2` along one
switching and back. -/
theorem mh_ergodic (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G) :
    ∃ n : ℕ, ∀ G G', 0 < (Matrix.of (mhKernel k p) ^ n) G G' := by
  have hM : ∀ G G', 0 ≤ Matrix.of (mhKernel k p) G G' := (mh_stochastic k p hp).1
  by_cases hsub : ∃ G G' : DegreeClass k, G ≠ G'
  · obtain ⟨G, G', hne⟩ := hsub
    have hirr : ∀ G G' : DegreeClass k, ∃ m, 0 < (Matrix.of (mhKernel k p) ^ m) G G' := by
      intro G G'
      obtain ⟨_, m, hm⟩ :=
        mh_reachable k p hp G (switching_connected G.1 G'.1 fun i => by rw [G.2, G'.2])
      exact ⟨m, hm⟩
    rcases (switching_connected G.1 G'.1 fun i => by rw [G.2, G'.2]).cases_head with
      h | ⟨X, ⟨u, v, x, y, hGX⟩, -⟩
    · exact absurd (Subtype.ext h) hne
    have hX := isSwitching_mem_class hGX
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := samp_isSwitching_ne hGX
    have hap : 0 < (Matrix.of (mhKernel k p) ^ 2) G G ∧
        0 < (Matrix.of (mhKernel k p) ^ 3) G G := by
      by_cases hux : G.1.Adj u x
      · -- the edges `vu`, `ux` share `u`: the proposal `(v, u, u, x)` is rejected
        refine mc_pow23_of_diag _ hM G (mhKernel_diag_pos p G (v, u, u, x) ?_ ?_)
        · exact mem_proposals.2 ⟨hGX.1.symm, hux, by simp [h4, h1.symm]⟩
        · exact fun hv => hv.2.1 rfl
      by_cases hvy : G.1.Adj v y
      · -- the edges `uv`, `vy` share `v`: the proposal `(u, v, v, y)` is rejected
        refine mc_pow23_of_diag _ hM G (mhKernel_diag_pos p G (u, v, v, y) ?_ ?_)
        · exact mem_proposals.2 ⟨hGX.1, hvy, by simp [h1, h3]⟩
        · exact fun hv => hv.2.1 rfl
      -- the triangle `G → X → Y → G`
      obtain ⟨Y, hGY⟩ := samp_exists_isSwitching (G := G.1) hGX.1 hGX.2.1.symm h2 h5.symm hux
        (fun e => hvy e.symm) (by simp [h2, h3])
      have hY := isSwitching_mem_class hGY
      have hadjX := samp_isSwitching_adj hGX
      have hXY : IsSwitching X Y u y v x := by
        refine ⟨(hadjX u y).2 (Or.inr (Or.inl rfl)), (hadjX v x).2 (Or.inr (Or.inr Sym2.eq_swap)),
          h2, h5, ?_, ?_, by simp [h1, h2], ?_⟩
        · rw [hadjX]
          simp [hux, h1, h2, h3, h6]
        · rw [hadjX]
          simp [hvy, h1.symm, h3.symm, h4, h5.symm, h6.symm]
        · rw [hGY.2.2.2.2.2.2.2, hGX.2.2.2.2.2.2.2, @Sym2.eq_swap _ y x, @Sym2.eq_swap _ y v,
            @Sym2.eq_swap _ x v]
          have a3 : s(u, y) ∉ G.1.edgeSet := hGX.2.2.2.2.1
          have a4 : s(v, x) ∉ G.1.edgeSet := fun e => hGX.2.2.2.2.2.1 (G.1.adj_symm e)
          ext e
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_or]
          have b3 : e = s(u, y) → e ∉ G.1.edgeSet := fun he => he ▸ a3
          have b4 : e = s(v, x) → e ∉ G.1.edgeSet := fun he => he ▸ a4
          tauto
      exact mc_pow23_of_triangle _ hM G ⟨X, hX⟩ ⟨Y, hY⟩
        (mhKernel_pos_of_isSwitching p hp (H := ⟨X, hX⟩) hGX)
        (mhKernel_pos_of_isSwitching p hp (G := ⟨X, hX⟩) (samp_isSwitching_symm hGX))
        (mhKernel_pos_of_isSwitching p hp (G := ⟨X, hX⟩) (H := ⟨Y, hY⟩) hXY)
        (mhKernel_pos_of_isSwitching p hp (G := ⟨Y, hY⟩) (samp_isSwitching_symm hGY))
    exact mc_primitive _ hM hirr G hap.1 hap.2
  · simp only [ne_eq, not_exists, not_not] at hsub
    refine ⟨1, fun G G' => ?_⟩
    obtain rfl := hsub G G'
    have he : univ.erase G = ∅ := by
      ext H
      simp [hsub H G]
    rw [pow_one, Matrix.of_apply, mhKernel, ite_eq_left rfl, he, sum_empty, sub_zero]
    exact one_pos

/-- After equilibrium is reached the chain samples `p` (`claim:swap_ergodic`): the `n`-step
transition probabilities tend to `p(G') / ∑_H p(H)`.

Proof: `p / ∑ p` is stationary by detailed balance, and the kernel is stochastic with a positive
power; the oscillation of each column of its powers then contracts geometrically. -/
theorem mh_converges (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    (G G' : DegreeClass k) :
    Tendsto (fun n : ℕ => (Matrix.of (mhKernel k p) ^ n) G G') atTop
      (𝓝 (p G' / ∑ H, p H)) := by
  obtain ⟨hM, hrow⟩ := mh_stochastic k p hp
  obtain ⟨N, hN⟩ := mh_ergodic k p hp
  set Z := ∑ H, p H with hZdef
  have hZ : 0 < Z := sum_pos (fun H _ => hp H) ⟨G, mem_univ _⟩
  refine mc_tendsto_pow (Matrix.of (mhKernel k p)) hM hrow N hN (fun H => p H / Z)
    (fun H => div_nonneg (hp H).le hZ.le) (by rw [← sum_div, ← hZdef, div_self hZ.ne'])
    (fun H' => ?_) G G'
  simp only [Matrix.of_apply]
  calc ∑ H, p H / Z * mhKernel k p H H'
      = ∑ H, p H' * mhKernel k p H' H / Z := sum_congr rfl fun H _ => by
        rw [div_mul_eq_mul_div, mh_detailed_balance k p hp H H']
    _ = p H' * (∑ H, mhKernel k p H' H) / Z := by rw [← sum_div, ← mul_sum]
    _ = p H' / Z := by rw [hrow H', mul_one]

end Peixoto2012
