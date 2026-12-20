module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The binary entropy: series and bounds for binomial coefficients

* The series `H(x) = -x ln x + x - ∑_{l ≥ 1} x^{l+1} / (l (l+1))` on `[0, 1]`, which converges
  exactly when `x ≤ 1`, with `x²/2 ≤ ∑_{l ≥ 1} x^{l+1}/(l(l+1)) ≤ x²`.
* The alternating series `(1 + x) ln (1 + x) = x + ∑_{l ≥ 1} (-1)^{l+1} x^{l+1} / (l (l+1))` on
  `[0, 1]`, whose sum lies in `[0, x²/2]`.
* The bounds `M H(m/M) - ln (M + 1) ≤ ln C(M, m) ≤ M H(m/M)`.

The sums over `l ≥ 1` are written over `l ≥ 0` with `l + 1` for `l`. -/

@[expose] public section

namespace Real

/-- The series for `|x| < 1`: `∑_{l ≥ 1} x^{l+1}/(l(l+1)) = x + (1 - x) ln (1 - x)`, from the
series of `-ln (1 - x)`. -/
private theorem hasSum_aux_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun l : ℕ => x ^ (l + 2) / ((l + 1) * (l + 2)))
      (x + (1 - x) * log (1 - x)) := by
  have h := hasSum_pow_div_log_of_abs_lt_one hx
  -- ∑ x^(l+2)/(l+1) = x * (-log (1-x))
  have hA : HasSum (fun l : ℕ => x ^ (l + 2) / (l + 1)) (x * -log (1 - x)) := by
    have := h.mul_left x
    convert this using 1
    funext l; ring
  -- ∑ x^(l+2)/(l+2) = -log(1-x) - x
  have hB : HasSum (fun l : ℕ => x ^ (l + 2) / (l + 2)) (-log (1 - x) - x) := by
    have := (hasSum_nat_add_iff' 1).mpr h
    convert this using 1
    · funext l; push_cast; ring_nf
    · simp
  convert hA.sub hB using 1
  · funext l
    have h1' : (l : ℝ) + 1 ≠ 0 := by positivity
    have h2' : (l : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  · ring

/-- The series for `0 ≤ x < 1`: `∑_{l ≥ 1} x^{l+1}/(l(l+1)) = x + (1 - x) ln (1 - x)`. -/
private theorem hasSum_aux_lt_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun l : ℕ => x ^ (l + 2) / ((l + 1) * (l + 2)))
      (x + (1 - x) * log (1 - x)) :=
  hasSum_aux_abs_lt_one (by rw [abs_lt]; constructor <;> linarith)

/-- The series at `x = 1` telescopes to `1`. -/
private theorem hasSum_aux_one :
    HasSum (fun l : ℕ => (1:ℝ) ^ (l + 2) / ((l + 1) * (l + 2))) 1 := by
  have key : ∀ l : ℕ,
      (1:ℝ) ^ (l + 2) / ((l + 1) * (l + 2)) = 1 / ((l:ℝ) + 1) - 1 / ((l + 1 : ℕ) + 1) := by
    intro l; push_cast
    have h1' : (l : ℝ) + 1 ≠ 0 := by positivity
    have h2' : (l : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  simp_rw [key]
  have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1) - 1 / ((i + 1 : ℕ) + 1)) =
        1 - 1 / ((n:ℝ) + 1) := by
      intro n
      rw [Finset.sum_range_sub' (fun i : ℕ => 1 / ((i:ℝ) + 1)) n]
      simp
    simp_rw [hs]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  · intro l
    rw [← key]; positivity

/-- `H(x) = -x ln x + x - ∑_{l ≥ 1} x^{l+1} / (l (l+1))` for `0 ≤ x ≤ 1`. -/
theorem hasSum_pow_div_mul_add_one_binEntropy {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasSum (fun l : ℕ => x ^ (l + 2) / ((l + 1) * (l + 2)))
      (-x * log x + x - binEntropy x) := by
  have e : -x * log x + x - binEntropy x = x + (1 - x) * log (1 - x) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp [negMulLog]; ring
  rw [e]
  rcases h1.lt_or_eq with h1 | rfl
  · exact hasSum_aux_lt_one h0 h1
  · simpa using hasSum_aux_one

/-- For `x ≥ 0`, the series `∑_{l ≥ 1} x^{l+1} / (l (l+1))` converges exactly when `x ≤ 1`. -/
theorem summable_pow_div_mul_add_one_iff {x : ℝ} (h0 : 0 ≤ x) :
    Summable (fun l : ℕ => x ^ (l + 2) / ((l + 1) * (l + 2))) ↔ x ≤ 1 := by
  refine ⟨fun hs => ?_, fun h1 => (hasSum_pow_div_mul_add_one_binEntropy h0 h1).summable⟩
  by_contra hx
  rw [not_le] at hx
  -- for `x > 1` the terms tend to `0`, but `(l + 2)² / x^(l+2) → 0` makes them exceed `1`
  have hA : ∀ᶠ l : ℕ in Filter.atTop, x ^ (l + 2) / ((l + 1) * (l + 2)) < 1 :=
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)
  have hB : ∀ᶠ l : ℕ in Filter.atTop, ((l + 2 : ℕ) : ℝ) ^ 2 / x ^ (l + 2) < 1 :=
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 hx).comp
      (Filter.tendsto_add_atTop_nat 2)).eventually (gt_mem_nhds one_pos)
  obtain ⟨l, hl1, hl2⟩ := (hA.and hB).exists
  have hxp : 0 < x ^ (l + 2) := by positivity
  have hd : (0:ℝ) < (l + 1) * (l + 2) := by positivity
  rw [div_lt_one hd] at hl1
  rw [div_lt_one hxp] at hl2
  push_cast at hl2
  nlinarith

/-- `∑_{l ≥ 1} x^{l+1} / (l (l+1)) ≤ x²` for `0 ≤ x ≤ 1`. -/
theorem tsum_pow_div_mul_add_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑' l : ℕ, x ^ (l + 2) / ((l + 1) * (l + 2)) ≤ x ^ 2 := by
  -- termwise `x^(l+2) ≤ x²`, and `∑ 1/((l+1)(l+2)) = 1`
  have h2 : HasSum (fun l : ℕ => x ^ 2 * ((1:ℝ) ^ (l + 2) / ((l + 1) * (l + 2)))) (x ^ 2 * 1) :=
    hasSum_aux_one.mul_left _
  rw [mul_one] at h2
  refine hasSum_le (fun l => ?_) (hasSum_pow_div_mul_add_one_binEntropy h0 h1).summable.hasSum h2
  rw [one_pow, mul_one_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity)

/-- `x²/2 ≤ ∑_{l ≥ 1} x^{l+1} / (l (l+1))` for `0 ≤ x ≤ 1`. -/
theorem le_tsum_pow_div_mul_add_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ 2 / 2 ≤ ∑' l : ℕ, x ^ (l + 2) / ((l + 1) * (l + 2)) := by
  -- the first term is `x²/2` and the terms are nonnegative
  have h := le_hasSum (hasSum_pow_div_mul_add_one_binEntropy h0 h1).summable.hasSum 0
    (fun j _ => by positivity)
  norm_num at h
  exact h

/-- `(1 + x) ln (1 + x) - x = ∑_{l ≥ 1} (-1)^{l+1} x^{l+1} / (l (l+1))` for `0 ≤ x ≤ 1`. -/
theorem hasSum_neg_one_pow_mul_pow_div_mul_add_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasSum (fun l : ℕ => (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2)))
      ((1 + x) * log (1 + x) - x) := by
  set f : ℕ → ℝ → ℝ := fun l y => (-1) ^ l * y ^ (l + 2) / ((l + 1) * (l + 2)) with hf
  set g : ℝ → ℝ := fun y => (1 + y) * log (1 + y) - y with hg
  -- the terms are bounded on `[0, 1]` by the summable `1/((l+1)(l+2))`
  have hu : Summable (fun l : ℕ => 1 / (((l:ℝ) + 1) * (l + 2))) := by
    simpa using hasSum_aux_one.summable
  have hbound : ∀ l, ∀ y ∈ Set.Icc (0:ℝ) 1, ‖f l y‖ ≤ 1 / (((l:ℝ) + 1) * (l + 2)) := by
    intro l y hy
    have hd : (0:ℝ) < (l + 1) * (l + 2) := by positivity
    rw [hf, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_nonneg hy.1, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hy.1 hy.2) hd.le
  -- for `|y| < 1`, the series of `ln (1 + y)`
  have hlt : ∀ y : ℝ, |y| < 1 → HasSum (fun l => f l y) (g y) := by
    intro y hy
    have h := hasSum_aux_abs_lt_one (x := -y) (by rwa [abs_neg])
    convert h using 1
    · funext l
      rw [hf, neg_pow y]
      ring
    · rw [hg]; ring_nf
  -- the sum is continuous on `[0, 1]`, and so is `g`; they agree on `[0, 1)`
  have hcont : ContinuousOn (fun y => ∑' l, f l y) (Set.Icc 0 1) :=
    continuousOn_tsum (fun l => (by rw [hf]; fun_prop : Continuous (f l)).continuousOn) hu hbound
  have hgcont : ContinuousOn g (Set.Icc 0 1) := by
    rw [hg]
    refine ((continuousOn_const.add continuousOn_id).mul
      ((continuousOn_const.add continuousOn_id).log fun y hy => ?_)).sub continuousOn_id
    exact (by linarith [hy.1] : (0:ℝ) < 1 + y).ne'
  have heq : Set.EqOn (fun y => ∑' l, f l y) g (Set.Icc 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ico 0 1) (fun y hy => ?_) hcont hgcont
      Set.Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one])
    exact (hlt y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])).tsum_eq
  have hs : Summable (fun l => f l x) := hu.of_norm_bounded fun l => hbound l x ⟨h0, h1⟩
  have e : ∑' l, f l x = g x := heq ⟨h0, h1⟩
  have := hs.hasSum
  rw [e] at this
  exact this

/-- The alternating sum `∑_{l ≥ 1} (-1)^{l+1} x^{l+1} / (l (l+1))` lies in `[0, x²/2]` for
`0 ≤ x ≤ 1`. -/
theorem tsum_neg_one_pow_mul_pow_div_mul_add_one_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ ∑' l : ℕ, (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2)) ∧
      ∑' l : ℕ, (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2)) ≤ x ^ 2 / 2 := by
  -- an alternating series with antitone terms: its sum lies between the first two partial sums
  set f : ℕ → ℝ := fun l => x ^ (l + 2) / ((l + 1) * (l + 2)) with hf
  have hrw : (fun l : ℕ => (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2))) =
      fun l => (-1) ^ l * f l := by
    funext l; rw [hf, mul_div_assoc]
  have hs := hasSum_neg_one_pow_mul_pow_div_mul_add_one h0 h1
  rw [hrw] at hs ⊢
  have ht := hs.tendsto_sum_nat
  rw [hs.tsum_eq]
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun l => ?_
    rw [hf]
    push_cast
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity)
      (by nlinarith)
  constructor
  · simpa using hanti.alternating_series_le_tendsto ht 0
  · simpa [hf] using hanti.tendsto_le_alternating_series ht 0

/-- The terms `p^k (1-p)^(M-k) C(M, k)` of the binomial expansion of `(p + (1 - p))^M` sum
to `1`. -/
private theorem sum_binomial_term (M : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (M + 1), p ^ k * (1 - p) ^ (M - k) * (M.choose k : ℝ) = 1 := by
  rw [← add_pow, add_sub_cancel, one_pow]

/-- For `0 ≤ p ≤ 1` with `M p = m`, the binomial term `p^k (1-p)^(M-k) C(M, k)` is largest at
`k = m`: consecutive terms increase below `m` and decrease above it. -/
private theorem binomial_term_le {M m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpm : (M : ℝ) * p = m) (hm : m ≤ M) (hk : k ≤ M) :
    p ^ k * (1 - p) ^ (M - k) * (M.choose k : ℝ) ≤
      p ^ m * (1 - p) ^ (M - m) * (M.choose m : ℝ) := by
  set T : ℕ → ℝ := fun k => p ^ k * (1 - p) ^ (M - k) * (M.choose k : ℝ) with hT
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hT0 : ∀ k, 0 ≤ T k := fun k => by rw [hT]; positivity
  -- the ratio of consecutive terms
  have step : ∀ k, k < M → T (k + 1) * ((k + 1) * (1 - p)) = T k * ((M - k) * p) := by
    intro k hkM
    have hc : ((M.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (M.choose k : ℝ) * ((M : ℝ) - k) := by
      have h' : ((M.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((M.choose k * (M - k) : ℕ) : ℝ) := by
        rw [Nat.choose_succ_right_eq]
      push_cast [Nat.cast_sub hkM.le] at h'
      exact h'
    have he : M - k = (M - (k + 1)) + 1 := by omega
    rw [hT]
    dsimp only
    rw [he]
    linear_combination (p ^ (k + 1) * (1 - p) ^ (M - (k + 1)) * (1 - p)) * hc
  have up : ∀ k, k < m → T k ≤ T (k + 1) := by
    intro k hkm
    have hkm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have hkM : (k : ℝ) < M := by exact_mod_cast hkm.trans_le hm
    have hp : 0 < p := by
      rcases hp0.lt_or_eq with hp | hp
      · exact hp
      · rw [← hp, mul_zero] at hpm
        linarith [k.cast_nonneg (α := ℝ)]
    have hpos : 0 < ((M : ℝ) - k) * p := mul_pos (by linarith) hp
    have hineq : ((k : ℝ) + 1) * (1 - p) ≤ ((M : ℝ) - k) * p := by nlinarith
    have h2 : T k * (((M : ℝ) - k) * p) ≤ T (k + 1) * (((M : ℝ) - k) * p) := by
      rw [← step k (by omega)]
      exact mul_le_mul_of_nonneg_left hineq (hT0 _)
    exact le_of_mul_le_mul_right h2 hpos
  have down : ∀ k, m ≤ k → k < M → T (k + 1) ≤ T k := by
    intro k hmk hkM
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have hkM' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
    have hq' : 0 < 1 - p := by
      rcases hq.lt_or_eq with hq | hq
      · exact hq
      · have : p = 1 := by linarith
        rw [this, mul_one] at hpm
        linarith
    have hpos : 0 < ((k : ℝ) + 1) * (1 - p) := by positivity
    have hineq : ((M : ℝ) - k) * p ≤ ((k : ℝ) + 1) * (1 - p) := by nlinarith
    have h2 : T (k + 1) * (((k : ℝ) + 1) * (1 - p)) ≤ T k * (((k : ℝ) + 1) * (1 - p)) := by
      rw [step k hkM]
      exact mul_le_mul_of_nonneg_left hineq (hT0 _)
    exact le_of_mul_le_mul_right h2 hpos
  rcases le_total k m with hkm | hmk
  · have : ∀ n, k ≤ n → n ≤ m → T k ≤ T n := by
      intro n hkn
      induction n, hkn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n hkn ih => exact fun hn => (ih (by omega)).trans (up n (by omega))
    exact this m hkm le_rfl
  · have : ∀ n, m ≤ n → n ≤ M → T n ≤ T m := by
      intro n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n hmn ih => exact fun hn => (down n hmn (by omega)).trans (ih (by omega))
    exact this k hmk hk

/-- For `0 < m < M` and `p = m / M`, `ln (p^m (1-p)^(M-m) C(M, m)) = ln C(M, m) - M H(p)`. -/
private theorem log_binomial_term {M m : ℕ} (hm : 0 < m) (hmM : m < M) :
    log ((m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ)) =
      log (M.choose m) - M * binEntropy (m / M) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast hm.trans hmM
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmM' : (m : ℝ) < M := by exact_mod_cast hmM
  have hp : (0 : ℝ) < m / M := div_pos hm' hM
  have hq : (0 : ℝ) < 1 - m / M := by rw [sub_pos, div_lt_one hM]; exact hmM'
  have hC : (0 : ℝ) < M.choose m := by exact_mod_cast Nat.choose_pos hmM.le
  have e1 : (M : ℝ) * (m / M) = m := mul_div_cancel₀ _ hM.ne'
  rw [log_mul (by positivity) hC.ne', log_mul (by positivity) (by positivity), log_pow, log_pow,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, Nat.cast_sub hmM.le]
  simp only [negMulLog]
  linear_combination (-log (m / M : ℝ)) * e1 + (log (1 - m / M : ℝ)) * e1

/-- `ln C(M, m) ≤ M H(m / M)`. -/
theorem log_choose_le_mul_binEntropy {M m : ℕ} (h : m ≤ M) :
    log (M.choose m) ≤ M * binEntropy (m / M) := by
  -- with `p = m / M`, the term `k = m` of `(p + (1 - p))^M = 1` is at most `1`
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases h.lt_or_eq with hmM | rfl
  · have hle : (m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ) ≤ 1 := by
      refine le_of_le_of_eq ?_ (sum_binomial_term M (m / M))
      have hp1 : (m / M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
      have hq : (0 : ℝ) ≤ 1 - m / M := sub_nonneg.mpr hp1
      exact Finset.single_le_sum
        (f := fun k => (m / M : ℝ) ^ k * (1 - m / M) ^ (M - k) * (M.choose k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (by omega))
    have hpos : 0 < (m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ) := by
      have hM : (0 : ℝ) < M := by exact_mod_cast hm.trans hmM
      have hq : (0 : ℝ) < 1 - m / M := by
        rw [sub_pos, div_lt_one hM]; exact_mod_cast hmM
      have hC : (0 : ℝ) < M.choose m := by exact_mod_cast Nat.choose_pos hmM.le
      positivity
    have := log_le_log hpos hle
    rw [log_one, log_binomial_term hm hmM] at this
    linarith
  · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [div_self this]

/-- `M H(m / M) - ln (M + 1) ≤ ln C(M, m)`. -/
theorem mul_binEntropy_sub_log_le_log_choose {M m : ℕ} (h : m ≤ M) :
    M * binEntropy (m / M) - log (M + 1) ≤ log (M.choose m) := by
  -- with `p = m / M`, the term `k = m` is the largest of the `M + 1` terms of
  -- `(p + (1 - p))^M = 1`, so it is at least `1 / (M + 1)`
  have hl : 0 ≤ log ((M : ℝ) + 1) := log_nonneg (by linarith [M.cast_nonneg (α := ℝ)])
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hl
  rcases h.lt_or_eq with hmM | rfl
  · have hM : (0 : ℝ) < M := by exact_mod_cast hm.trans hmM
    have hp0 : (0 : ℝ) ≤ m / M := by positivity
    have hp1 : (m / M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) hM.le
    have hpm : (M : ℝ) * (m / M) = m := mul_div_cancel₀ _ hM.ne'
    have hge :
        1 ≤ ((M : ℝ) + 1) * ((m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ)) := by
      calc (1 : ℝ) = ∑ k ∈ Finset.range (M + 1),
            (m / M : ℝ) ^ k * (1 - m / M) ^ (M - k) * (M.choose k : ℝ) :=
            (sum_binomial_term M (m / M)).symm
        _ ≤ ∑ k ∈ Finset.range (M + 1),
            (m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ) :=
            Finset.sum_le_sum fun k hk =>
              binomial_term_le hp0 hp1 hpm h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = ((M : ℝ) + 1) * ((m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hpos : 0 < (m / M : ℝ) ^ m * (1 - m / M) ^ (M - m) * (M.choose m : ℝ) := by
      have hq : (0 : ℝ) < 1 - m / M := by
        rw [sub_pos, div_lt_one hM]; exact_mod_cast hmM
      have hC : (0 : ℝ) < M.choose m := by exact_mod_cast Nat.choose_pos hmM.le
      have hp : (0 : ℝ) < m / M := by positivity
      positivity
    have := log_le_log one_pos hge
    rw [log_one, log_mul (by positivity) hpos.ne', log_binomial_term hm hmM] at this
    linarith
  · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simpa [div_self this] using hl

/-- `t ↦ t H(m / t)` is monotone on `[m, ∞)`. -/
theorem mul_binEntropy_div_le_mul_binEntropy_div {m t u : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t)
    (htu : t ≤ u) : t * binEntropy (m / t) ≤ u * binEntropy (m / u) := by
  -- `H` is concave with `H(0) = 0`, so `(t/u) H(m/t) ≤ H((t/u)(m/t)) = H(m/u)`
  have hu0 : 0 ≤ u := by linarith
  rcases (hm.trans hmt).lt_or_eq with ht | ht
  · have hu : 0 < u := by linarith
    have hx : m / t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hm ht.le, div_le_one_of_le₀ hmt ht.le⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hb : 0 ≤ 1 - t / u := sub_nonneg.mpr (div_le_one_of_le₀ htu hu.le)
    have hc := strictConcave_binEntropy.concaveOn.2 hx h0 (div_nonneg ht.le hu.le) hb
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, binEntropy_zero] at hc
    have e : t / u * (m / t) = m / u := by field_simp
    rw [e] at hc
    calc t * binEntropy (m / t) = u * (t / u * binEntropy (m / t)) := by field_simp
      _ ≤ u * binEntropy (m / u) := mul_le_mul_of_nonneg_left hc hu.le
  · rw [← ht, zero_mul]
    exact mul_nonneg hu0 (binEntropy_nonneg (div_nonneg hm hu0)
      (div_le_one_of_le₀ (hmt.trans htu) hu0))

end Real
