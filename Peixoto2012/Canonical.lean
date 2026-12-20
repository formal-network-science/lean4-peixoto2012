module

public import Peixoto2012.SimpleGraphs.Standard
public import Peixoto2012.External.BickelChen2009.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Data.Nat.Choose.Cast

/-! # The canonical stochastic blockmodel (Secs. II, III A and VI)

The canonical ensemble puts an edge between two vertices of blocks `r` and `s` with probability
`w_rs`, independently. The paper uses it three times:

* Sec. II: the canonical and microcanonical ensembles become equivalent when the `e_rs` are large,
  "since fluctuations around the mean value can be neglected": a binomial count `e` with mean
  `M w` deviates from its mean by a fraction `δ` with probability at most `(1 - w)/(δ² M w)`;
* Sec. III A: Eq. (5) "has been derived by other means [by Bickel and Chen] (expressed as a
  log-likelihood function), for the canonical variant": the canonical log-likelihood, maximized
  over `w`, is minus the sum of `N_rs H(m_rs / N_rs)` over the block pairs, `m_rs` edges in
  `N_rs` places;
* Sec. VI: stochastic blockmodels "belong to the family of exponential random graphs": the
  canonical log-likelihood is affine in the block counts `e_rs`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The relative fluctuations of a binomial count vanish (`claim:canonical_equiv`, Sec. II): the
probability that a count with `M` trials and probability `w` deviates from its mean `M w` by at
least `δ M w` is at most `(1 - w) / (δ² M w)`.

Proof: Chebyshev's inequality, with the variance `∑_j (j - M w)² C(M, j) w^j (1 - w)^(M - j) =
M w (1 - w)` of the binomial distribution (the variance of the Bernstein polynomials). -/
theorem canonical_equiv {M : ℕ} {w δ : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hδ : 0 < δ)
    (hM : 0 < M) :
    ∑ j ∈ (range (M + 1)).filter (fun j : ℕ => δ * (M * w) ≤ |(j : ℝ) - M * w|),
        (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j) ≤
      (1 - w) / (δ ^ 2 * (M * w)) := by
  have hMw : 0 < (M : ℝ) * w := mul_pos (Nat.cast_pos.2 hM) hw0
  have ha0 : 0 < δ * (M * w) := mul_pos hδ hMw
  have hp : ∀ j, 0 ≤ (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j) := fun j => by
    have : 0 ≤ 1 - w := sub_nonneg.2 hw1
    positivity
  -- the variance of the binomial distribution
  have hvar : ∑ j ∈ range (M + 1), (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j) *
      ((j : ℝ) - M * w) ^ 2 = M * w * (1 - w) := by
    have h := congrArg (Polynomial.eval w) (bernsteinPolynomial.variance ℝ M)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one,
      bernsteinPolynomial, nsmul_eq_mul] at h
    rw [← h]
    refine sum_congr rfl fun j _ => ?_
    ring
  calc ∑ j ∈ (range (M + 1)).filter (fun j : ℕ => δ * (M * w) ≤ |(j : ℝ) - M * w|),
        (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j)
      ≤ ∑ j ∈ (range (M + 1)).filter (fun j : ℕ => δ * (M * w) ≤ |(j : ℝ) - M * w|),
          (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j) *
            (((j : ℝ) - M * w) ^ 2 / (δ * (M * w)) ^ 2) := by
        refine sum_le_sum fun j hj => ?_
        have h1 : 1 ≤ ((j : ℝ) - M * w) ^ 2 / (δ * (M * w)) ^ 2 := by
          rw [one_le_div (by positivity), ← sq_abs ((j : ℝ) - M * w)]
          exact pow_le_pow_left₀ ha0.le (mem_filter.1 hj).2 2
        exact le_mul_of_one_le_right (hp j) h1
    _ ≤ ∑ j ∈ range (M + 1), (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j) *
          (((j : ℝ) - M * w) ^ 2 / (δ * (M * w)) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
          mul_nonneg (hp j) (by positivity)
    _ = M * w * (1 - w) / (δ * (M * w)) ^ 2 := by
        rw [← hvar]
        simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    _ = (1 - w) / (δ ^ 2 * (M * w)) := by
        field_simp

/-- The log-likelihood of a simple graph `G` in the canonical ensemble with edge probabilities
`w`: `∑_{i < j} (A_ij ln w_{b_i b_j} + (1 - A_ij) ln (1 - w_{b_i b_j}))`, written over ordered
pairs with a factor `1/2`. -/
noncomputable def canonicalLogLikelihood (b : V → β) (w : β → β → ℝ) (G : SimpleGraph V) : ℝ :=
  (1 / 2) * ∑ i, ∑ j with j ≠ i,
    ((simpleAdj G i j : ℝ) * log (w (b i) (b j)) +
      (1 - (simpleAdj G i j : ℝ)) * log (1 - w (b i) (b j)))

/-- The maximized canonical log-likelihood: minus
`∑_{r < s} n_r n_s H(e_rs / (n_r n_s)) + ∑_r C(n_r, 2) H((e_rr/2) / C(n_r, 2))`, written over
ordered pairs of blocks with a factor `1/2` off the diagonal. -/
noncomputable def profileLogLikelihood (b : V → β) (G : SimpleGraph V) : ℝ :=
  -((1 / 2) * ∑ r, ∑ s with s ≠ r, (blockSize b r * blockSize b s : ℝ) *
      binEntropy (blockEdges b (simpleAdj G) r s / (blockSize b r * blockSize b s)) +
    ∑ r, ((blockSize b r).choose 2 : ℝ) *
      binEntropy ((blockEdges b (simpleAdj G) r r / 2 : ℝ) / (blockSize b r).choose 2))

omit [DecidableEq V] in
/-- `∑_rs f_rs ∑_{i ∈ r} ∑_{j ∈ s} g_ij = ∑_ij f_{b_i b_j} g_ij`: a sum over pairs of vertices
grouped by the pair of their blocks. -/
private theorem ll_canonical_regroup (b : V → β) (g : V → V → ℝ) (f : β → β → ℝ) :
    ∑ r, ∑ s, f r s * ∑ i, ∑ j, (if b i = r ∧ b j = s then g i j else 0) =
      ∑ i, ∑ j, f (b i) (b j) * g i j := by
  simp only [mul_sum]
  calc ∑ r, ∑ s, ∑ i, ∑ j, f r s * (if b i = r ∧ b j = s then g i j else 0)
      = ∑ r, ∑ i, ∑ s, ∑ j, f r s * (if b i = r ∧ b j = s then g i j else 0) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, f r s * (if b i = r ∧ b j = s then g i j else 0) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ r, ∑ j, ∑ s, f r s * (if b i = r ∧ b j = s then g i j else 0) := sum_comm
    _ = ∑ i, ∑ j, ∑ r, ∑ s, f r s * (if b i = r ∧ b j = s then g i j else 0) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, f (b i) (b j) * g i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_eq_single (b i), Fintype.sum_eq_single (b j)]
        · simp
        · intro s hs; simp [Ne.symm hs]
        · intro r hr; exact sum_eq_zero fun s _ => by simp [Ne.symm hr]

omit [Fintype β] in
/-- The block counts of a simple graph, as a real double sum over the pairs of distinct
vertices. -/
private theorem ll_canonical_blockEdges (b : V → β) (G : SimpleGraph V) (r s : β) :
    (blockEdges b (simpleAdj G) r s : ℝ) = ∑ i, ∑ j,
      if b i = r ∧ b j = s then (if j ≠ i then (simpleAdj G i j : ℝ) else 0) else 0 := by
  simp only [blockEdges, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [simpleAdj]
  · simp [h]

omit [Fintype β] in
/-- The number of ordered pairs of distinct vertices in blocks `r` and `s`:
`n_r (n_s - δ_rs)`. -/
private theorem ll_canonical_pairs (b : V → β) (r s : β) :
    ∑ i, ∑ j, (if b i = r ∧ b j = s then (if j ≠ i then (1 : ℝ) else 0) else 0) =
      blockSize b r * (blockSize b s - if r = s then 1 else 0) := by
  have hsize : ∀ t, (blockSize b t : ℝ) = ∑ i, if b i = t then (1 : ℝ) else 0 := fun t => by
    rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]
  have hrow : ∀ i, ∑ j, (if b i = r ∧ b j = s then (if j ≠ i then (1 : ℝ) else 0) else 0) =
      (if b i = r then (1 : ℝ) else 0) * (blockSize b s - if r = s then 1 else 0) := by
    intro i
    by_cases hi : b i = r
    · simp only [hi, true_and, ite_true, one_mul, hsize s]
      rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ (fun j => if b j = s then (1 : ℝ) else 0) (mem_univ i)]
      have hrest : ∑ j ∈ univ.erase i, (if b j = s then (if j ≠ i then (1 : ℝ) else 0) else 0) =
          ∑ j ∈ univ.erase i, if b j = s then (1 : ℝ) else 0 :=
        sum_congr rfl fun j hj => by rw [ite_eq_left (ne_of_mem_erase hj)]
      rw [hrest, hi]
      by_cases hrs : r = s <;> simp [hrs]
    · simp [hi]
  rw [sum_congr rfl fun i _ => hrow i, ← sum_mul, ← hsize]

omit [DecidableEq V] in
/-- `τ(x) = -H(x)`. -/
private theorem ll_canonical_tau (x : ℝ) : External.BickelChen2009.tau x = -binEntropy x := by
  rw [External.BickelChen2009.tau, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog]
  ring

/-- Eq. (5) as the canonical log-likelihood (`claim:bickel_chen`, Sec. III A): over edge
probabilities in `(0, 1)` the canonical log-likelihood is at most the profile value, which the
maximum-likelihood probabilities `m_rs / N_rs` attain (with `0 ln 0 = 0` at the ends).

Proof: grouped by the ordered pairs of blocks, the log-likelihood is Bickel and Chen's
`(1/2) ∑_rs (e_rs ln w_rs + (N_rs - e_rs) ln (1 - w_rs))`, with `N_rs = n_r (n_s - δ_rs)` ordered
pairs of distinct vertices, and its maximum over `w` is their likelihood modularity
(`External.BickelChen2009.profile`), `-(1/2) ∑_rs N_rs H(e_rs / N_rs)`. -/
theorem bickel_chen (b : V → β) (G : SimpleGraph V) :
    (∀ w : β → β → ℝ, (∀ r s, 0 < w r s ∧ w r s < 1) →
      canonicalLogLikelihood b w G ≤ profileLogLikelihood b G) ∧
    canonicalLogLikelihood b
        (fun r s => if r = s then (blockEdges b (simpleAdj G) r r / 2 : ℝ) / (blockSize b r).choose 2
          else blockEdges b (simpleAdj G) r s / (blockSize b r * blockSize b s)) G =
      profileLogLikelihood b G := by
  -- the block pairs: `N_rs` ordered pairs of distinct vertices, `O_rs = e_rs` of them adjacent
  set N : β → β → ℝ := fun r s =>
    ∑ i, ∑ j, if b i = r ∧ b j = s then (if j ≠ i then (1 : ℝ) else 0) else 0 with hN
  set O : β → β → ℝ := fun r s => (blockEdges b (simpleAdj G) r s : ℝ) with hO
  have hNval : ∀ r s, N r s = blockSize b r * (blockSize b s - if r = s then 1 else 0) :=
    ll_canonical_pairs b
  have hA1 : ∀ i j, (simpleAdj G i j : ℝ) ≤ 1 := fun i j => by
    unfold simpleAdj; split_ifs <;> simp
  have hON : ∀ r s, 0 ≤ O r s ∧ O r s ≤ N r s := fun r s => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [show O r s = _ from ll_canonical_blockEdges b G r s, hN]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs <;> simp [hA1]
  -- the canonical log-likelihood, grouped by block pairs
  have hLL : ∀ w, canonicalLogLikelihood b w G = External.BickelChen2009.logLikelihood N O w := by
    intro w
    have hNO : ∀ r s, N r s - O r s = ∑ i, ∑ j,
        if b i = r ∧ b j = s then (if j ≠ i then 1 - (simpleAdj G i j : ℝ) else 0) else 0 := by
      intro r s
      simp only [hN, hO, ll_canonical_blockEdges, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have h1 : ∑ r, ∑ s, log (w r s) * O r s = ∑ i, ∑ j,
        log (w (b i) (b j)) * (if j ≠ i then (simpleAdj G i j : ℝ) else 0) := by
      simp only [hO, ll_canonical_blockEdges]
      exact ll_canonical_regroup b _ (fun r s => log (w r s))
    have h2 : ∑ r, ∑ s, log (1 - w r s) * (N r s - O r s) = ∑ i, ∑ j,
        log (1 - w (b i) (b j)) * (if j ≠ i then 1 - (simpleAdj G i j : ℝ) else 0) := by
      simp only [hNO]
      exact ll_canonical_regroup b _ (fun r s => log (1 - w r s))
    unfold canonicalLogLikelihood External.BickelChen2009.logLikelihood
    congr 1
    rw [show ∑ r, ∑ s, (O r s * log (w r s) + (N r s - O r s) * log (1 - w r s)) =
        ∑ r, ∑ s, log (w r s) * O r s + ∑ r, ∑ s, log (1 - w r s) * (N r s - O r s) by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring]
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  -- the profile is minus the sum of the binary entropies
  have hQ : External.BickelChen2009.likelihoodModularity N O = profileLogLikelihood b G := by
    have hsplit : ∀ r, ∑ s, N r s * External.BickelChen2009.tau (O r s / N r s) =
        N r r * External.BickelChen2009.tau (O r r / N r r) +
          ∑ s with s ≠ r, N r s * External.BickelChen2009.tau (O r s / N r s) := fun r => by
      rw [filter_ne']
      exact (add_sum_erase _ _ (mem_univ r)).symm
    have hoff : ∀ r, ∑ s with s ≠ r, N r s * External.BickelChen2009.tau (O r s / N r s) =
        -∑ s with s ≠ r, (blockSize b r * blockSize b s : ℝ) *
          binEntropy (blockEdges b (simpleAdj G) r s / (blockSize b r * blockSize b s)) :=
      fun r => by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun s hs => ?_
        rw [hNval, ite_eq_right (mem_filter.1 hs).2.symm, sub_zero, ll_canonical_tau]
        ring
    have hdiag : ∀ r, N r r * External.BickelChen2009.tau (O r r / N r r) =
        -2 * (((blockSize b r).choose 2 : ℝ) *
          binEntropy ((blockEdges b (simpleAdj G) r r / 2 : ℝ) / (blockSize b r).choose 2)) :=
      fun r => by
        rw [hNval, ite_eq_left rfl, Nat.cast_choose_two, ll_canonical_tau,
          div_div_div_cancel_right₀ two_ne_zero]
        ring
    unfold External.BickelChen2009.likelihoodModularity profileLogLikelihood
    rw [sum_congr rfl fun r _ => hsplit r, sum_add_distrib, sum_congr rfl fun r _ => hdiag r,
      sum_congr rfl fun r _ => hoff r, sum_neg_distrib, ← mul_sum]
    ring
  have hprof := External.BickelChen2009.profile N O hON
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [hLL, ← hQ]
    exact hprof.1 w hw
  · rw [hLL, ← hQ, ← hprof.2]
    congr 1
    funext r s
    split_ifs with h
    · subst h
      rw [hNval, ite_eq_left rfl, Nat.cast_choose_two, div_div_div_cancel_right₀ two_ne_zero]
    · rw [hNval, ite_eq_right h, sub_zero]

/-- Stochastic blockmodels are exponential random graphs (`claim:ergm`, Sec. VI): the canonical
log-likelihood is `∑_rs θ_rs e_rs / 2 + c` with `θ_rs = ln (w_rs / (1 - w_rs))` and `c` not
depending on the graph. -/
theorem ergm (b : V → β) (w : β → β → ℝ) (hw : ∀ r s, 0 < w r s ∧ w r s < 1) :
    ∃ c : ℝ, ∀ G : SimpleGraph V,
      canonicalLogLikelihood b w G =
        (1 / 2) * ∑ r, ∑ s, log (w r s / (1 - w r s)) * blockEdges b (simpleAdj G) r s + c := by
  refine ⟨(1 / 2) * ∑ i, ∑ j with j ≠ i, log (1 - w (b i) (b j)), fun G => ?_⟩
  have hθ : ∀ r s, log (w r s / (1 - w r s)) = log (w r s) - log (1 - w r s) := fun r s =>
    log_div (hw r s).1.ne' (sub_pos.2 (hw r s).2).ne'
  -- `∑_rs θ_rs e_rs = ∑_{i ≠ j} θ_{b_i b_j} A_ij`
  have h1 : ∑ r, ∑ s, log (w r s / (1 - w r s)) * (blockEdges b (simpleAdj G) r s : ℝ) =
      ∑ i, ∑ j with j ≠ i, log (w (b i) (b j) / (1 - w (b i) (b j))) * simpleAdj G i j := by
    simp only [ll_canonical_blockEdges, ll_canonical_regroup]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  unfold canonicalLogLikelihood
  rw [h1, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hθ]
  ring

end Peixoto2012
