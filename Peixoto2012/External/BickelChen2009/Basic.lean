module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Bickel and Chen (2009): the likelihood modularity

P. J. Bickel and A. Chen, *A nonparametric view of network models and Newman–Girvan and other
modularities*, Proceedings of the National Academy of Sciences 106, 21068-21073 (2009),
section "Newman–Girvan and Likelihood Modularities".

For a fixed assignment `e` of the nodes to `K` communities, with `O_ab` the block sums of the
adjacency matrix (`O_aa` twice the number of edges inside community `a`) and `n_ab = n_a n_b`
for `a ≠ b`, `n_aa = n_a (n_a - 1)`, the conditional log-likelihood of the adjacency matrix under
the block model with edge probabilities `P` is
`(1/2) ∑_ab (O_ab log P_ab + (n_ab - O_ab) log (1 - P_ab))`, and maximizing it over `P` gives the
likelihood modularity `Q_LM = (1/2) ∑_ab n_ab τ(O_ab / n_ab)`,
`τ(x) = x log x + (1 - x) log (1 - x)`. -/

@[expose] public section

namespace External.BickelChen2009

open Finset Real

variable {K : Type*} [Fintype K]

/-- `τ(x) = x log x + (1 - x) log (1 - x)`. -/
noncomputable def tau (x : ℝ) : ℝ := x * log x + (1 - x) * log (1 - x)

/-- The conditional log-likelihood `(1/2) ∑_ab (O_ab log P_ab + (n_ab - O_ab) log (1 - P_ab))`. -/
noncomputable def logLikelihood (n O P : K → K → ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b, (O a b * log (P a b) + (n a b - O a b) * log (1 - P a b))

/-- The likelihood modularity `Q_LM = (1/2) ∑_ab n_ab τ(O_ab / n_ab)`. -/
noncomputable def likelihoodModularity (n O : K → K → ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b, n a b * tau (O a b / n a b)

/-- `x ln P ≤ x ln x + P - x` for `x ≥ 0` and `P > 0`, from `ln t ≤ t - 1` at `t = P / x`. -/
private theorem mul_log_le_mul_log_add {x P : ℝ} (hx : 0 ≤ x) (hP : 0 < P) :
    x * log P ≤ x * log x + (P - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hP hx)
    rw [Real.log_div hP.ne' hx.ne'] at h
    have h' : x * (log P - log x) ≤ x * (P / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h'
    linarith

/-- The Bernoulli log-likelihood of one pair of communities is at most its profile:
`O ln P + (n - O) ln (1 - P) ≤ n τ(O / n)` for `0 ≤ O ≤ n` and `0 < P < 1`. -/
private theorem pair_le {n O P : ℝ} (h0 : 0 ≤ O) (h1 : O ≤ n) (hP0 : 0 < P) (hP1 : P < 1) :
    O * log P + (n - O) * log (1 - P) ≤ n * tau (O / n) := by
  rcases (h0.trans h1).eq_or_lt with hn | hn
  · subst hn
    have hO : O = 0 := le_antisymm h1 h0
    subst hO
    simp
  · have hx0 : 0 ≤ O / n := div_nonneg h0 hn.le
    have hx1 : 0 ≤ 1 - O / n := by rw [sub_nonneg, div_le_one hn]; exact h1
    have a := mul_log_le_mul_log_add hx0 hP0
    have b := mul_log_le_mul_log_add hx1 (sub_pos.2 hP1)
    have key : O / n * log P + (1 - O / n) * log (1 - P) ≤ tau (O / n) := by
      unfold tau; linarith
    have h := mul_le_mul_of_nonneg_left key hn.le
    have e : n * (O / n * log P + (1 - O / n) * log (1 - P)) =
        O * log P + (n - O) * log (1 - P) := by
      field_simp
    linarith

/-- The Bernoulli log-likelihood of one pair of communities at `P = O / n` is its profile. -/
private theorem pair_eq {n O : ℝ} (h0 : 0 ≤ O) (h1 : O ≤ n) :
    O * log (O / n) + (n - O) * log (1 - O / n) = n * tau (O / n) := by
  rcases (h0.trans h1).eq_or_lt with hn | hn
  · subst hn
    have hO : O = 0 := le_antisymm h1 h0
    subst hO
    simp
  · have h : n * (O / n) = O := mul_div_cancel₀ O hn.ne'
    unfold tau
    linear_combination (log (1 - O / n) - log (O / n)) * h

/-- The likelihood modularity is the profile log-likelihood: for `0 ≤ O_ab ≤ n_ab`, the
log-likelihood with edge probabilities in `(0, 1)` is at most `Q_LM`, and it equals `Q_LM` at
`P = O / n` (with `0 log 0 = 0` when `O_ab ∈ {0, n_ab}`).

Proof: the profile of a Bernoulli log-likelihood, as in Bickel and Chen. For each pair `(a, b)`,
`O ln P + (n - O) ln (1 - P) ≤ n τ(O / n)` by Gibbs' inequality (`ln t ≤ t - 1` at `t = P / x`
and at `t = (1 - P) / (1 - x)`, `x = O / n`), with equality at `P = O / n`. -/
theorem profile (n O : K → K → ℝ) (hO : ∀ a b, 0 ≤ O a b ∧ O a b ≤ n a b) :
    (∀ P : K → K → ℝ, (∀ a b, 0 < P a b ∧ P a b < 1) →
      logLikelihood n O P ≤ likelihoodModularity n O) ∧
    logLikelihood n O (fun a b => O a b / n a b) = likelihoodModularity n O := by
  refine ⟨fun P hP => ?_, ?_⟩
  · unfold logLikelihood likelihoodModularity
    gcongr with a _ b _
    exact pair_le (hO a b).1 (hO a b).2 (hP a b).1 (hP a b).2
  · unfold logLikelihood likelihoodModularity
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => pair_eq (hO a b).1 (hO a b).2

end External.BickelChen2009
