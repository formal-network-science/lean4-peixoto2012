module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Peixoto2012.Multigraphs.SoftDegree
public import Peixoto2012.SimpleGraphs.SoftMaximum

/-! # Sec. IV A: the maximum of the multigraph entropy under the constraints

Maximizing the entropy (29) of the soft degree-corrected multigraph ensemble under the constraints
(13)-(14) gives the nonlinear system (30)-(32). -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Topology

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- **Eqs. (30)-(32)** (`eq:bose`): at a maximizer of the entropy (29) under the constraints
(13)-(14), with every entry positive, there are multipliers with
`x_(r,κ),(s,κ') = n_(r,κ) n_(s,κ') / (exp (λ_rs + μ_(r,κ) + μ_(s,κ')) - 1)`. -/
theorem equation30 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x) (hint : ∀ a c, 0 < x a c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c) →
      softMultigraphEntropy n y ≤ softMultigraphEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) - 1) := by
  have hN : ∀ a c, 0 < n a * n c := fun a c => mul_pos (hn a) (hn c)
  let φ : β × K → β × K → ℝ → ℝ :=
    fun a c t => (n a * n c + t) * binEntropy (n a * n c / (n a * n c + t))
  let D : β × K → β × K → ℝ := fun a c => log (n a * n c + x a c) - log (x a c)
  have hφ : ∀ a c, HasDerivAt (φ a c) (D a c) (x a c) := by
    intro a c
    have hNx : 0 < n a * n c + x a c := add_pos (hN a c) (hint a c)
    have hNne := (hN a c).ne'
    have hxne := (hint a c).ne'
    have h1p : 1 - n a * n c / (n a * n c + x a c) = x a c / (n a * n c + x a c) := by
      field_simp; ring
    have hp0 : n a * n c / (n a * n c + x a c) ≠ 0 := (div_pos (hN a c) hNx).ne'
    have hp1 : n a * n c / (n a * n c + x a c) ≠ 1 := by
      intro h
      have : x a c / (n a * n c + x a c) = 0 := by rw [← h1p, h, sub_self]
      exact (div_pos (hint a c) hNx).ne' this
    have hq := (hasDerivAt_const (x a c) (n a * n c)).div
      ((hasDerivAt_id' (x a c)).const_add (n a * n c)) hNx.ne'
    have h1 := ((hasDerivAt_id' (x a c)).const_add (n a * n c)).mul
      ((hasDerivAt_binEntropy hp0 hp1).comp (x a c) hq)
    refine h1.congr_deriv ?_
    simp only [D, Function.comp_apply, Pi.div_apply, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      negMulLog_def, h1p, log_div hNne hNx.ne', log_div hxne hNx.ne']
    field_simp
    ring
  have hDsym : ∀ a c, D a c = D c a := by
    intro a c; simp only [D, hx.1 a c, mul_comm (n a) (n c)]
  have hstat : ∀ h : β × K → β × K → ℝ, (∀ a c, h a c = h c a) →
      (∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0) → (∀ a, ∑ c, h a c = 0) →
      ∑ a, ∑ c, D a c * h a c = 0 := by
    intro h hs hb hr
    refine lagr_deriv_eq_zero φ D hφ h ?_
    have hbox : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a c, 0 ≤ x a c + t * h a c := by
      simp only [Filter.eventually_all]
      intro a c
      have hcont : Tendsto (fun t : ℝ => x a c + t * h a c) (𝓝 0) (𝓝 (x a c)) := by
        have : Continuous (fun t : ℝ => x a c + t * h a c) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hcont.eventually (Ioi_mem_nhds (hint a c))] with t ht
      exact le_of_lt ht
    filter_upwards [hbox] with t ht
    have hc : SoftConstraints κ n e (fun a c => x a c + t * h a c) := by
      refine ⟨fun a c => show x a c + t * h a c = x c a + t * h c a by rw [hx.1 a c, hs a c],
        fun r s => ?_, fun a => ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb r s, hx.2.1 r s, mul_zero,
          add_zero]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr a, hx.2.2 a, mul_zero, add_zero]
    have := hmax _ hc ht
    simp only [softMultigraphEntropy] at this
    simp only [φ]
    linarith
  obtain ⟨lam, mu, hlam, hD⟩ := lagr_multipliers D hDsym hstat
  refine ⟨lam, mu, hlam, fun a c => ?_⟩
  have hNx : 0 < n a * n c + x a c := add_pos (hN a c) (hint a c)
  have hxne := (hint a c).ne'
  have := (hn a).ne'
  have := (hn c).ne'
  have h1 : (n a * n c + x a c) / x a c - 1 = n a * n c / x a c := by
    field_simp; ring
  rw [← hD a c]
  simp only [D]
  rw [exp_sub, exp_log hNx, exp_log (hint a c), h1]
  field_simp

end Peixoto2012
