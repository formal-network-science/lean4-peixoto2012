module

public import Peixoto2012.External.Taylor1981.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import MarkovChains.Convergence.Basic
import MarkovChains.Period.Basic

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

/-- An irreducible nonnegative matrix with closed walks of lengths `2` and `3` at one index is
primitive: the greatest common divisor of the lengths of its circuits is one
(`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one` of the package MarkovChains). -/
private lemma mc_primitive (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hirr : ∀ i j, ∃ m, 0 < (M ^ m) i j) (i₀ : ι) (h2 : 0 < (M ^ 2) i₀ i₀)
    (h3 : 0 < (M ^ 3) i₀ i₀) : M.IsPrimitive := by
  have : Nonempty ι := ⟨i₀⟩
  refine (Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one hM).2
    ⟨(Matrix.isIrreducible_iff_exists_pow_pos hM).2 fun i j => ?_, fun m => ⟨fun h => ?_,
      fun h k _ => h.trans (one_dvd k)⟩⟩
  · obtain ⟨a, ha⟩ := hirr i i₀
    obtain ⟨b, hb⟩ := hirr i₀ j
    exact ⟨a + 2 + b, by omega,
      Matrix.pow_add_apply_pos hM (Matrix.pow_add_apply_pos hM ha h2) hb⟩
  · exact (Nat.dvd_add_right (h 2 ⟨two_pos, i₀, h2⟩)).1 (h 3 ⟨three_pos, i₀, h3⟩)

/-- A positive diagonal entry gives closed walks of lengths `2` and `3`. -/
private lemma mc_pow23_of_diag (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (i : ι)
    (h : 0 < M i i) : 0 < (M ^ 2) i i ∧ 0 < (M ^ 3) i i := by
  have h1 : 0 < (M ^ 1) i i := by rwa [pow_one]
  have h2 : 0 < (M ^ 2) i i := Matrix.pow_add_apply_pos hM h1 h1
  exact ⟨h2, Matrix.pow_add_apply_pos hM h2 h1⟩

/-- A triangle `i → j → l → i` with the return step `j → i` gives closed walks of lengths `2`
and `3`. -/
private lemma mc_pow23_of_triangle (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (i j l : ι)
    (hij : 0 < M i j) (hji : 0 < M j i) (hjl : 0 < M j l) (hli : 0 < M l i) :
    0 < (M ^ 2) i i ∧ 0 < (M ^ 3) i i := by
  have e : ∀ a b, M a b = (M ^ 1) a b := fun a b => by rw [pow_one]
  rw [e] at hij hji hjl hli
  have h2 : 0 < (M ^ 2) i l := Matrix.pow_add_apply_pos hM hij hjl
  exact ⟨Matrix.pow_add_apply_pos hM hij hji, Matrix.pow_add_apply_pos hM h2 hli⟩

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
    refine Matrix.pow_add_apply_pos hM hm ?_
    rw [pow_one]
    exact mhKernel_pos_of_isSwitching p hp (G := ⟨_, hb⟩) hsw

/-- The kernel of the chain is primitive: irreducible by the switching theorem of Taylor, and
aperiodic.

Aperiodicity: if the class has two graphs, a first switching `(u, v, x, y)` leaves some graph
`G`. If `ux` or `vy` is an edge of `G`, two edges of `G` share a vertex and the proposal that
swaps them is rejected, so the diagonal entry at `G` is positive. Otherwise the switchings
`(u, v, x, y)` and `(u, v, y, x)` of `G` and the switching `(u, y, v, x)` between their results
form a triangle, a closed walk of length `3` next to the closed walk of length `2` along one
switching and back. -/
private theorem mh_isPrimitive (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G) :
    (Matrix.of (mhKernel k p)).IsPrimitive := by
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
    refine ⟨hM, 1, one_pos, fun G G' => ?_⟩
    obtain rfl := hsub G G'
    have he : univ.erase G = ∅ := by
      ext H
      simp [hsub H G]
    rw [pow_one, Matrix.of_apply, mhKernel, ite_eq_left rfl, he, sum_empty, sub_zero]
    exact one_pos

/-- The chain is ergodic (`claim:swap_ergodic`): some power of its kernel has every entry
positive (irreducible by the switching theorem of Taylor, and aperiodic, `mh_isPrimitive`). -/
theorem mh_ergodic (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G) :
    ∃ n : ℕ, ∀ G G', 0 < (Matrix.of (mhKernel k p) ^ n) G G' :=
  let ⟨n, _, hn⟩ := (mh_isPrimitive k p hp).exists_pos_pow
  ⟨n, hn⟩

/-- After equilibrium is reached the chain samples `p` (`claim:swap_ergodic`): the `n`-step
transition probabilities tend to `p(G') / ∑_H p(H)`.

Proof: `p / ∑ p` is stationary by detailed balance, and the kernel is stochastic and primitive, so
that its powers converge to the stationary law (`MarkovChain.tendsto_pow_apply` of the package
MarkovChains, by Doeblin's contraction). -/
theorem mh_converges (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    (G G' : DegreeClass k) :
    Tendsto (fun n : ℕ => (Matrix.of (mhKernel k p) ^ n) G G') atTop
      (𝓝 (p G' / ∑ H, p H)) := by
  obtain ⟨hM, hrow⟩ := mh_stochastic k p hp
  set Z := ∑ H, p H with hZdef
  have hZ : 0 < Z := sum_pos (fun H _ => hp H) ⟨G, mem_univ _⟩
  refine MarkovChain.tendsto_pow_apply (π := fun H => p H / Z)
    (Matrix.mem_rowStochastic_iff_sum.2 ⟨hM, hrow⟩) (mh_isPrimitive k p hp)
    ⟨fun H => div_nonneg (hp H).le hZ.le, by rw [← sum_div, ← hZdef, div_self hZ.ne'],
      funext fun H' => ?_⟩ G G'
  calc ∑ H, p H / Z * mhKernel k p H H'
      = ∑ H, p H' * mhKernel k p H' H / Z := sum_congr rfl fun H _ => by
        rw [div_mul_eq_mul_div, mh_detailed_balance k p hp H H']
    _ = p H' * (∑ H, mhKernel k p H' H) / Z := by rw [← sum_div, ← mul_sum]
    _ = p H' / Z := by rw [hrow H', mul_one]

end Peixoto2012
