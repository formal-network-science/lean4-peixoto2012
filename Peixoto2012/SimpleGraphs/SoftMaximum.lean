module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Peixoto2012.SimpleGraphs.SoftDegree

/-! # Sec. III B: the maximum of the entropy under the constraints

Maximizing the entropy (10) of the soft degree-corrected ensemble under the constraints (13)-(14)
gives the nonlinear system (12), with Lagrange multipliers `λ_rs` and `μ_(r,κ)`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Topology

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- Lagrange multipliers for the linear constraints (13)-(14) on symmetric matrices: if the linear
form `h ↦ ∑_{a,c} D_ac h_ac` vanishes on every symmetric `h` whose block sums
`∑_{k,k'} h_(r,k),(s,k')` and row sums `∑_c h_ac` vanish, then it is a combination of these
constraint forms and of the forms `h ↦ h_ac - h_ca`. Evaluated at the matrix units, and with `D`
symmetric, this gives `D_ac = λ_rs + μ_a + μ_c` with `λ` symmetric. -/
lemma lagr_multipliers (D : β × K → β × K → ℝ) (hD : ∀ a c, D a c = D c a)
    (hker : ∀ h : β × K → β × K → ℝ, (∀ a c, h a c = h c a) →
      (∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0) → (∀ a, ∑ c, h a c = 0) →
      ∑ a, ∑ c, D a c * h a c = 0) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, D a c = lam a.1 c.1 + mu a + mu c := by
  let ev : β × K → β × K → ((β × K → β × K → ℝ) →ₗ[ℝ] ℝ) :=
    fun a c => (LinearMap.proj (R := ℝ) (φ := fun _ : β × K => ℝ) c).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : β × K => β × K → ℝ) a)
  have hev : ∀ a c h, ev a c h = h a c := fun _ _ _ => rfl
  let L : (β × K) × (β × K) ⊕ (β × β) ⊕ (β × K) → ((β × K → β × K → ℝ) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun p => ev p.1 p.2 - ev p.2 p.1)
      (Sum.elim (fun q => ∑ k, ∑ k', ev (q.1, k) (q.2, k')) (fun a => ∑ c, ev a c))
  let F : (β × K → β × K → ℝ) →ₗ[ℝ] ℝ := ∑ a, ∑ c, D a c • ev a c
  have hspan : F ∈ Submodule.span ℝ (Set.range L) := by
    refine mem_span_of_iInf_ker_le_ker fun h hh => ?_
    rw [Submodule.mem_iInf] at hh
    have hL : ∀ j, L j h = 0 := fun j => LinearMap.mem_ker.1 (hh j)
    rw [LinearMap.mem_ker]
    have h1 : ∀ a c, h a c = h c a := fun a c =>
      sub_eq_zero.1 (by simpa [L, hev] using hL (.inl (a, c)))
    have h2 : ∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0 := fun r s => by
      simpa [L, hev, LinearMap.sum_apply] using hL (.inr (.inl (r, s)))
    have h3 : ∀ a, ∑ c, h a c = 0 := fun a => by
      simpa [L, hev, LinearMap.sum_apply] using hL (.inr (.inr a))
    simpa [F, hev, LinearMap.sum_apply] using hker h h1 h2 h3
  obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  have hval : ∀ a c, D a c = coef (.inl (a, c)) - coef (.inl (c, a)) +
      coef (.inr (.inl (a.1, c.1))) + coef (.inr (.inr a)) := by
    intro a c
    let E0 : β × K → β × K → ℝ := fun a' c' => if a' = a ∧ c' = c then 1 else 0
    have key := LinearMap.congr_fun hcoef E0
    have hF : F E0 = D a c := by
      simp [F, hev, LinearMap.sum_apply, E0, ite_and, Finset.sum_ite_irrel]
    have hsym : ∀ p : (β × K) × (β × K), L (.inl p) E0 =
        (if p = (a, c) then 1 else 0) - (if p = (c, a) then 1 else 0) := by
      intro p
      simp [L, hev, E0, Prod.ext_iff, and_comm]
    have hblock : ∀ q : β × β, L (.inr (.inl q)) E0 = if q = (a.1, c.1) then 1 else 0 := by
      intro q
      simp [L, hev, E0, LinearMap.sum_apply, Prod.ext_iff, ite_and, Finset.sum_ite_irrel]
    have hrow : ∀ b, L (.inr (.inr b)) E0 = if b = a then 1 else 0 := by
      intro b
      simp [L, hev, E0, LinearMap.sum_apply, ite_and, Finset.sum_ite_irrel]
    rw [← hF, ← key, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [LinearMap.smul_apply, smul_eq_mul, hsym, hblock, hrow, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨fun r s => (coef (.inr (.inl (r, s))) + coef (.inr (.inl (s, r)))) / 2,
    fun a => coef (.inr (.inr a)) / 2, fun r s => by ring, fun a c => ?_⟩
  have h1 := hval a c
  have h2 := hval c a
  rw [← hD a c] at h2
  simp only
  linarith

/-- First-order condition along a line: if each `φ_ac` has derivative `D_ac` at `x_ac` and
`t ↦ ∑_{a,c} φ_ac (x_ac + t h_ac)` has a local maximum at `t = 0`, then
`∑_{a,c} D_ac h_ac = 0`. -/
lemma lagr_deriv_eq_zero {ι : Type*} [Fintype ι] {x : ι → ι → ℝ} (φ : ι → ι → ℝ → ℝ)
    (D : ι → ι → ℝ) (hφ : ∀ a c, HasDerivAt (φ a c) (D a c) (x a c)) (h : ι → ι → ℝ)
    (hloc : ∀ᶠ t in 𝓝 0, ∑ a, ∑ c, φ a c (x a c + t * h a c) ≤ ∑ a, ∑ c, φ a c (x a c)) :
    ∑ a, ∑ c, D a c * h a c = 0 := by
  have hd : HasDerivAt (fun t => ∑ a, ∑ c, φ a c (x a c + t * h a c))
      (∑ a, ∑ c, D a c * h a c) 0 := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun c _ => ?_
    have hin : HasDerivAt (fun t : ℝ => x a c + t * h a c) (h a c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h a c)).const_add (x a c)
    exact (hφ a c).comp_of_eq 0 hin (by simp)
  refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
  filter_upwards [hloc] with t ht
  simpa using ht

/-- **Eqs. (12)-(14)** (`eq:fermi`, `eq:econst`, `eq:kconst`): at a maximizer of the entropy (10)
under the constraints (13)-(14), with every entry strictly between `0` and `n_a n_c`, there are
Lagrange multipliers `λ_rs` (symmetric) and `μ_(r,κ)` with
`x_(r,κ),(s,κ') = n_(r,κ) n_(s,κ') / (exp (λ_rs + μ_(r,κ) + μ_(s,κ')) + 1)`. -/
theorem equation12 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x)
    (hint : ∀ a c, 0 < x a c ∧ x a c < n a * n c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c ∧ y a c ≤ n a * n c) →
      softSimpleEntropy n y ≤ softSimpleEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) + 1) := by
  have hN : ∀ a c, 0 < n a * n c := fun a c => mul_pos (hn a) (hn c)
  have hp : ∀ a c, 0 < x a c / (n a * n c) := fun a c => div_pos (hint a c).1 (hN a c)
  have hp1 : ∀ a c, 0 < 1 - x a c / (n a * n c) := fun a c => by
    rw [sub_pos, div_lt_one (hN a c)]; exact (hint a c).2
  let φ : β × K → β × K → ℝ → ℝ := fun a c t => n a * n c * binEntropy (t / (n a * n c))
  let D : β × K → β × K → ℝ :=
    fun a c => log (1 - x a c / (n a * n c)) - log (x a c / (n a * n c))
  have hφ : ∀ a c, HasDerivAt (φ a c) (D a c) (x a c) := by
    intro a c
    have h1 := ((hasDerivAt_binEntropy (hp a c).ne' (by linarith [hp1 a c])).comp (x a c)
      ((hasDerivAt_id (x a c)).div_const (n a * n c))).const_mul (n a * n c)
    refine h1.congr_deriv ?_
    have := (hN a c).ne'
    simp only [D]
    field_simp
    exact mul_div_cancel_left₀ _ this
  have hDsym : ∀ a c, D a c = D c a := by
    intro a c; simp only [D, hx.1 a c, mul_comm (n a) (n c)]
  have hstat : ∀ h : β × K → β × K → ℝ, (∀ a c, h a c = h c a) →
      (∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0) → (∀ a, ∑ c, h a c = 0) →
      ∑ a, ∑ c, D a c * h a c = 0 := by
    intro h hs hb hr
    refine lagr_deriv_eq_zero φ D hφ h ?_
    have hbox : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a c,
        0 ≤ x a c + t * h a c ∧ x a c + t * h a c ≤ n a * n c := by
      simp only [Filter.eventually_all]
      intro a c
      have hcont : Tendsto (fun t : ℝ => x a c + t * h a c) (𝓝 0) (𝓝 (x a c)) := by
        have : Continuous (fun t : ℝ => x a c + t * h a c) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hcont.eventually (Ioo_mem_nhds (hint a c).1 (hint a c).2)] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    filter_upwards [hbox] with t ht
    have hc : SoftConstraints κ n e (fun a c => x a c + t * h a c) := by
      refine ⟨fun a c => show x a c + t * h a c = x c a + t * h c a by rw [hx.1 a c, hs a c],
        fun r s => ?_, fun a => ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb r s, hx.2.1 r s, mul_zero,
          add_zero]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr a, hx.2.2 a, mul_zero, add_zero]
    have := hmax _ hc ht
    simp only [softSimpleEntropy] at this
    simp only [φ]
    linarith
  obtain ⟨lam, mu, hlam, hD⟩ := lagr_multipliers D hDsym hstat
  refine ⟨lam, mu, hlam, fun a c => ?_⟩
  rw [← hD a c]
  simp only [D]
  rw [exp_sub, exp_log (hp1 a c), exp_log (hp a c)]
  have := (hN a c).ne'
  have := (hint a c).1.ne'
  have := (hn a).ne'
  have := (hn c).ne'
  field_simp
  ring

/-- The hypotheses of Eq. (12) can be met: with one block and one expected degree `κ = 1/2`, two
vertices and `e = 1`, the constraints (13)-(14) leave the single matrix `x = 1`, which lies strictly
between `0` and `n n = 4` and is therefore the maximizer. -/
theorem equation12_hypotheses_satisfiable :
    ∃ (κ : Fin 1 → ℝ) (n : Fin 1 × Fin 1 → ℝ) (e : Fin 1 → Fin 1 → ℝ)
      (x : Fin 1 × Fin 1 → Fin 1 × Fin 1 → ℝ),
      (∀ a, 0 < n a) ∧ SoftConstraints κ n e x ∧ (∀ a c, 0 < x a c ∧ x a c < n a * n c) ∧
        ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c ∧ y a c ≤ n a * n c) →
          softSimpleEntropy n y ≤ softSimpleEntropy n x := by
  refine ⟨fun _ => 1 / 2, fun _ => 2, fun _ _ => 1, fun _ _ => 1, fun _ => by norm_num,
    ⟨fun _ _ => rfl, fun _ _ => by simp, fun _ => by norm_num⟩,
    fun _ _ => ⟨by norm_num, by norm_num⟩, fun y hy _ => le_of_eq ?_⟩
  have hy1 : ∀ a c, y a c = 1 := by
    intro a c
    have h := hy.2.1 a.1 c.1
    simp only [Fin.sum_univ_one] at h
    rw [show a = (a.1, 0) from Prod.ext rfl (Subsingleton.elim _ _),
      show c = (c.1, 0) from Prod.ext rfl (Subsingleton.elim _ _)]
    exact h
  simp only [softSimpleEntropy, hy1]

end Peixoto2012
