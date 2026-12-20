module

public import Peixoto2012.SimpleGraphs.Count
public import Peixoto2012.Basic.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Cast

/-! # Sec. III A: simple graphs, the entropy of the standard stochastic blockmodel

The entropy of the ensemble of simple graphs with given block counts (the counts are in
`Peixoto2012.SimpleGraphs.Count`): the compact form (5) with explicit error bounds for
Stirling's approximation, the expansion (6), the sparse form (7), and the directed ensembles
(Eq. (9)).

"`≅`" (Stirling) is stated as a two-sided bound with its error term written out, and "dropping the
last term" (sparse limit) as a bound on the dropped term. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- `E = ∑_rs e_rs / 2`, the number of edges of an undirected graph with block counts `e`. -/
noncomputable def undirectedEdges [Fintype β] (e : β → β → ℕ) : ℝ := (∑ r, ∑ s, (e r s : ℝ)) / 2

/-- `E = ∑_rs e_rs`, the number of edges of a directed graph with block counts `e`. -/
noncomputable def directedEdges [Fintype β] (e : β → β → ℕ) : ℝ := ∑ r, ∑ s, (e r s : ℝ)

/-- `∑_rs e_rs ln (e_rs / (n_r n_s))`. -/
noncomputable def edgeLogSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (e r s : ℝ) * log (e r s / (n r * n s))

/-- `∑_rs n_r n_s ∑_{l ≥ 1} (e_rs / (n_r n_s))^{l+1} / (l (l+1))`. -/
noncomputable def densitySeriesSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (n r * n s : ℝ) *
    ∑' l : ℕ, ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2))

/-- The right-hand side of Eq. (7): `E - (1/2) ∑_rs e_rs ln (e_rs / (n_r n_s))`. -/
noncomputable def sparseSimple [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  undirectedEdges e - (1 / 2) * edgeLogSum n e

/-- The directed form of Eq. (7): `E - ∑_rs e_rs ln (e_rs / (n_r n_s))`. -/
noncomputable def sparseDirected [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  directedEdges e - edgeLogSum n e

/-- The error term of Eq. (5):
`∑_rs ln (1 + n_r n_s) + ∑_r e_rr (1 + ln n_r) / (2 (n_r - 1))`. -/
noncomputable def stirlingErrorSimple [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, log (1 + n r * n s) + ∑ r, (e r r : ℝ) * (1 + log (n r)) / (2 * ((n r : ℝ) - 1))

/-- **Eq. (3)** (`eq:h`): `H(x) = -x ln x - (1 - x) ln (1 - x)`. -/
theorem equation3 (x : ℝ) : binEntropy x = -x * log x - (1 - x) * log (1 - x) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

/-- **Eq. (4)** (`eq:hexp`): `H(x) = -x ln x + x - ∑_{l ≥ 1} x^{l+1} / (l (l+1))` for
`0 ≤ x ≤ 1`. -/
theorem equation4 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binEntropy x = -x * log x + x - ∑' l : ℕ, x ^ (l + 2) / ((l + 1) * (l + 2)) := by
  have h := (hasSum_pow_div_mul_add_one_binEntropy h0 h1).tsum_eq
  linarith

/-- Stirling's approximation as the paper uses it (`eq:stirling_binom`, Sec. III A):
`ln C(N, m) ≅ N H(m / N)`, with `N H(m/N) - ln (N + 1) ≤ ln C(N, m) ≤ N H(m/N)`.

Proof: the term `k = m` of the binomial expansion of `(p + (1 - p))^N = 1`, `p = m/N`, is at most
`1` and the largest of its `N + 1` terms; this gives the bounds for every `N`, which Stirling's
formula for the factorials gives only up to unquantified lower-order terms. -/
theorem stirling_binom {N m : ℕ} (h : m ≤ N) :
    N * binEntropy (m / N) - log (N + 1) ≤ log (N.choose m) ∧
      log (N.choose m) ≤ N * binEntropy (m / N) :=
  ⟨mul_binEntropy_sub_log_le_log_choose h, log_choose_le_mul_binEntropy h⟩

/-! ### Auxiliary identities and inequalities -/

/-- `x ln (x / T) = x ln x - x ln T` for `T ≠ 0` (both sides vanish at `x = 0`). -/
lemma ent_mul_log_div (x : ℝ) {T : ℝ} (hT : T ≠ 0) : x * log (x / T) = x * log x - x * log T := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hT]; ring

/-- `T H(k / T) = T ln T - k ln k - (T - k) ln (T - k)` for `0 ≤ k ≤ T`. -/
lemma ent_mul_binEntropy_div {T k : ℝ} (hk : 0 ≤ k) (hkT : k ≤ T) :
    T * binEntropy (k / T) = T * log T - k * log k - (T - k) * log (T - k) := by
  rcases (hk.trans hkT).eq_or_lt with hT | hT
  · subst hT
    obtain rfl : k = 0 := le_antisymm hkT hk
    simp
  · rw [equation3]
    have h1 : 1 - k / T = (T - k) / T := by field_simp
    have h2 : T * (k / T) = k := mul_div_cancel₀ k hT.ne'
    have h3 : T * ((T - k) / T) = T - k := mul_div_cancel₀ _ hT.ne'
    rw [h1]
    calc T * (-(k / T) * log (k / T) - (T - k) / T * log ((T - k) / T))
        = -(T * (k / T)) * log (k / T) - T * ((T - k) / T) * log ((T - k) / T) := by ring
      _ = -(k * log (k / T)) - (T - k) * log ((T - k) / T) := by rw [h2, h3]; ring
      _ = _ := by rw [ent_mul_log_div k hT.ne', ent_mul_log_div (T - k) hT.ne']; ring

/-- The convex function `x ↦ x ln x` lies above its tangent at `x > 0`:
`(ln x + 1) (y - x) ≤ y ln y - x ln x` for `y ≥ 0`. -/
lemma ent_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (log x + 1) * (y - x) ≤ y * log y - x * log x := by
  rcases hy.eq_or_lt with rfl | hy
  · simp; linarith
  · have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hy.le
    have e : y * (x / y - 1) = x - y := by field_simp
    rw [e] at h'
    linarith

/-- The series form (4) of `N H(k / N)` for `0 ≤ k ≤ N`:
`N H(k/N) = k - k ln (k/N) - N ∑_{l ≥ 1} (k/N)^{l+1} / (l (l+1))`. -/
lemma ent_mul_binEntropy_div_eq_series {N k : ℝ} (hk : 0 ≤ k) (hkN : k ≤ N) :
    N * binEntropy (k / N) =
      k - k * log (k / N) - N * ∑' l : ℕ, (k / N) ^ (l + 2) / ((l + 1) * (l + 2)) := by
  rcases (hk.trans hkN).eq_or_lt with hN | hN
  · subst hN
    obtain rfl : k = 0 := le_antisymm hkN hk
    simp
  · rw [equation4 (div_nonneg hk hN.le) (div_le_one_of_le₀ hkN hN.le)]
    have h : N * (k / N) = k := mul_div_cancel₀ k hN.ne'
    calc N * (-(k / N) * log (k / N) + k / N - ∑' l : ℕ, (k / N) ^ (l + 2) / ((l + 1) * (l + 2)))
        = -(N * (k / N)) * log (k / N) + N * (k / N) -
            N * ∑' l : ℕ, (k / N) ^ (l + 2) / ((l + 1) * (l + 2)) := by ring
      _ = _ := by rw [h]; ring

/-- For `A ≤ B`, the function `x ↦ (A - x) ln (A - x) - (B - x) ln (B - x)` is convex on
`[0, A]`: its second derivative is `1 / (A - x) - 1 / (B - x) ≥ 0`. -/
lemma ent_convexOn_gap {A B : ℝ} (hAB : A ≤ B) :
    ConvexOn ℝ (Set.Icc 0 A) fun x => (A - x) * log (A - x) - (B - x) * log (B - x) := by
  have hcont : Continuous fun x : ℝ => (A - x) * log (A - x) - (B - x) * log (B - x) :=
    (continuous_const.sub continuous_id).mul_log.sub (continuous_const.sub continuous_id).mul_log
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 A) hcont.continuousOn
    (f' := fun x => log (B - x) - log (A - x)) (f'' := fun x => 1 / (A - x) - 1 / (B - x))
    ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have hA : 0 < A - x := by linarith [hx.2]
    have hB : 0 < B - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y => A - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub A
    have h2 : HasDerivAt (fun y => B - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub B
    have hA' : HasDerivAt (fun y => (A - y) * log (A - y)) ((log (A - x) + 1) * -1) x :=
      (hasDerivAt_mul_log hA.ne').comp x h1
    have hB' : HasDerivAt (fun y => (B - y) * log (B - y)) ((log (B - x) + 1) * -1) x :=
      (hasDerivAt_mul_log hB.ne').comp x h2
    exact ((hA'.sub hB').congr_deriv (by ring)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hA : 0 < A - x := by linarith [hx.2]
    have hB : 0 < B - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y => A - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub A
    have h2 : HasDerivAt (fun y => B - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub B
    exact ((h2.log hB.ne').sub (h1.log hA.ne')).congr_deriv (by field_simp; ring)
      |>.hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hA : 0 < A - x := by linarith [hx.2]
    have : 1 / (B - x) ≤ 1 / (A - x) := one_div_le_one_div_of_le hA (by linarith)
    show 0 ≤ 1 / (A - x) - 1 / (B - x)
    linarith

/-- The error of the compact form on the diagonal. Replacing the `A = κ n (n - 1)` places of a
block by `B = κ n²` raises `T H(m/T)` by at most `m (1 + ln n) / (n - 1)`: the gap
`D(m) = B H(m/B) - A H(m/A)` is convex in `m` with `D(0) = 0`, so `D(m) ≤ (m / A) D(A)`, and
`D(A) = κ n ln n + κ n (n - 1) ln (n / (n - 1)) ≤ κ n (1 + ln n)`. -/
lemma ent_gap {κ n m A B : ℝ} (hκ : 0 < κ) (hn : 1 < n) (hA : A = κ * (n * (n - 1)))
    (hB : B = κ * (n * n)) (hm : 0 ≤ m) (hmA : m ≤ A) :
    B * binEntropy (m / B) - A * binEntropy (m / A) ≤ m * (1 + log n) / (n - 1) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hApos : 0 < A := by rw [hA]; positivity
  have hBA : B - A = κ * n := by rw [hA, hB]; ring
  have hAB : A ≤ B := by
    have : 0 < κ * n := by positivity
    linarith
  rw [ent_mul_binEntropy_div hm (hmA.trans hAB), ent_mul_binEntropy_div hm hmA]
  have hconv := (ent_convexOn_gap hAB).2 (show (0 : ℝ) ∈ Set.Icc 0 A from ⟨le_rfl, hApos.le⟩)
    (show A ∈ Set.Icc 0 A from ⟨hApos.le, le_rfl⟩)
    (show (0 : ℝ) ≤ 1 - m / A by rw [sub_nonneg]; exact div_le_one_of_le₀ hmA hApos.le)
    (show 0 ≤ m / A from div_nonneg hm hApos.le) (by ring)
  have hpt : (1 - m / A) • (0 : ℝ) + (m / A) • A = m := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  rw [hpt] at hconv
  simp only [smul_eq_mul, sub_zero, sub_self, zero_mul, log_zero, zero_sub] at hconv
  -- `B ln B - A ln A - (B - A) ln (B - A) ≤ κ n (1 + ln n)`
  have hlogB : log B = log κ + (log n + log n) := by
    rw [hB, log_mul hκ.ne' (by positivity), log_mul hn0.ne' hn0.ne']
  have hlogA : log A = log κ + (log n + log (n - 1)) := by
    rw [hA, log_mul hκ.ne' (by positivity), log_mul hn0.ne' hn1.ne']
  have hlogBA : log (B - A) = log κ + log n := by
    rw [hBA, log_mul hκ.ne' hn0.ne']
  have hratio : (n - 1) * (log n - log (n - 1)) ≤ 1 := by
    have h := log_le_sub_one_of_pos (div_pos hn0 hn1)
    rw [log_div hn0.ne' hn1.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hn1.le
    have e : (n - 1) * (n / (n - 1) - 1) = 1 := by field_simp; ring
    linarith
  have hQ : B * log B - A * log A - (B - A) * log (B - A) ≤ κ * n * (1 + log n) := by
    rw [hlogB, hlogA, hlogBA, hA, hB]
    have := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ κ * n)
    nlinarith
  have hfin : m / A * (κ * n * (1 + log n)) = m * (1 + log n) / (n - 1) := by
    rw [hA]; field_simp
  have hmA' : 0 ≤ m / A := div_nonneg hm hApos.le
  have := mul_le_mul_of_nonneg_left hQ hmA'
  have expand : m / A * (B * log B - A * log A - (B - A) * log (B - A)) =
      B * log B - A * log A + ((1 - m / A) * (A * log A - B * log B) +
        m / A * -((B - A) * log (B - A))) := by
    field_simp; ring
  nlinarith

/-- Stirling's bounds for `C(a b, m)` with the casts of the block sizes pushed inside. -/
lemma ent_stirling_mul (a b m : ℕ) (h : m ≤ a * b) :
    (a * b : ℝ) * binEntropy (m / (a * b)) - log (1 + a * b) ≤ log ((a * b).choose m) ∧
      log ((a * b).choose m) ≤ (a * b : ℝ) * binEntropy (m / (a * b)) := by
  have h' := stirling_binom h
  push_cast at h'
  rwa [add_comm ((a : ℝ) * b) 1] at h'

/-- A symmetric double sum is twice the sum below the diagonal plus the diagonal:
`(1/2) ∑_rs f_rs = ∑_{s < r} f_rs + (1/2) ∑_r f_rr`. -/
lemma ent_sum_symm [Fintype β] [LinearOrder β] (f : β → β → ℝ) (hf : ∀ r s, f r s = f s r) :
    (1 / 2) * ∑ r, ∑ s, f r s = ∑ r, ∑ s with s < r, f r s + (1 / 2) * ∑ r, f r r := by
  have h1 : ∀ r, ∑ s, f r s = ∑ s with s < r, f r s + f r r + ∑ s with r < s, f r s := by
    intro r
    rw [← sum_filter_add_sum_filter_not univ (fun s => s < r)]
    have : (univ.filter fun s => ¬ s < r) = insert r (univ.filter fun s => r < s) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
      constructor
      · intro h
        rcases h.lt_or_eq with h | h
        · exact Or.inr h
        · exact Or.inl h.symm
      · rintro (rfl | h)
        · exact le_rfl
        · exact h.le
    rw [this, sum_insert (by simp)]
    ring
  have h2 : ∑ r, ∑ s with r < s, f r s = ∑ r, ∑ s with s < r, f r s := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [hf]
  rw [sum_congr rfl fun r _ => h1 r, sum_add_distrib, sum_add_distrib, h2]
  ring

/-- For nonnegative terms, the sum below the diagonal plus the diagonal is at most the full
double sum. -/
lemma ent_sum_lt_add_diag_le [Fintype β] [LinearOrder β] (g : β → β → ℝ)
    (hg : ∀ r s, 0 ≤ g r s) :
    ∑ r, ∑ s with s < r, g r s + ∑ r, g r r ≤ ∑ r, ∑ s, g r s := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun s => s < r)]
  gcongr
  exact single_le_sum (fun s _ => hg r s) (by simp)

/-- A sum split into the terms `s ≠ r` and the term `s = r`. -/
lemma ent_sum_ne_add [Fintype β] [DecidableEq β] (f : β → ℝ) (r : β) :
    ∑ s, f s = ∑ s with s ≠ r, f s + f r := by
  rw [← sum_filter_add_sum_filter_not univ (fun s => s ≠ r)]
  simp [filter_eq']

/-- The diagonal factor of Eq. (2), `Ω_rr = C(C(n, 2), e/2)`, against the compact form
`(1/2) n² H(e / n²)`: Stirling's bounds for `C(n, 2)` places, then the gap of `ent_gap` between
`C(n, 2)` and `n² / 2` places. -/
lemma ent_diag_simple {n e : ℕ} (he : Even e) (hd : e ≤ n * (n - 1)) :
    log ((n.choose 2).choose (e / 2)) ≤ (1 / 2) * ((n : ℝ) * n * binEntropy (e / (n * n))) ∧
      (1 / 2) * ((n : ℝ) * n * binEntropy (e / (n * n))) - log (1 + n * n) -
          e * (1 + log n) / (2 * ((n : ℝ) - 1)) ≤
        log ((n.choose 2).choose (e / 2)) := by
  obtain ⟨k, rfl⟩ := he
  have hk2 : (k + k) / 2 = k := by omega
  rw [hk2]
  have hkA : k ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    generalize n * (n - 1) = P at hd
    omega
  have hAr : ((n.choose 2 : ℕ) : ℝ) = (1 / 2) * (n * (n - 1)) := by
    rw [Nat.cast_choose_two]; ring
  have hcompact : (1 / 2) * ((n : ℝ) * n * binEntropy (((k + k : ℕ) : ℝ) / (n * n))) =
      ((1 / 2) * (n * n)) * binEntropy (k / ((1 / 2) * (n * n))) := by
    rcases eq_or_ne ((n : ℝ) * n) 0 with h0 | h0
    · simp [h0]
    · have : (k : ℝ) / ((1 / 2) * (n * n)) = ((k + k : ℕ) : ℝ) / (n * n) := by
        push_cast; field_simp; ring
      rw [this]; ring
  rw [hcompact]
  have hst := stirling_binom hkA
  rw [hAr] at hst
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkA' : (k : ℝ) ≤ (1 / 2) * (n * (n - 1)) := by rw [← hAr]; exact_mod_cast hkA
  have hAB : (1 / 2) * ((n : ℝ) * (n - 1)) ≤ (1 / 2) * (n * n) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hmono := mul_binEntropy_div_le_mul_binEntropy_div hk0 hkA' hAB
  refine ⟨hst.2.trans hmono, ?_⟩
  have hlog1 : log ((1 / 2) * ((n : ℝ) * (n - 1)) + 1) ≤ log (1 + n * n) := by
    apply log_le_log (by linarith)
    have : (0 : ℝ) ≤ n * n := by positivity
    linarith
  rcases le_or_gt n 1 with hn | hn
  · -- at most one vertex: no place and no edge
    have hc : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    obtain rfl : k = 0 := by omega
    simp only [Nat.cast_zero, zero_div, binEntropy_zero, mul_zero, add_zero, zero_mul, sub_zero]
    have : 0 ≤ log (1 + (n : ℝ) * n) := log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    rw [hc]
    simp only [Nat.choose_self, Nat.cast_one, log_one]
    linarith
  · have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hgap := ent_gap (κ := 1 / 2) (n := n) (m := k) (A := (1 / 2) * (n * (n - 1)))
      (B := (1 / 2) * (n * n)) (by norm_num) hn' rfl rfl hk0 hkA'
    have hD : ((k + k : ℕ) : ℝ) * (1 + log n) / (2 * ((n : ℝ) - 1)) =
        k * (1 + log n) / (n - 1) := by
      push_cast; field_simp; ring
    rw [hD]
    linarith [hst.1]

/-- The diagonal factor of Eq. (8) without self-loops, `C(n (n - 1), e)`, against the compact
form `n² H(e / n²)`. -/
lemma ent_diag_loopless {n e : ℕ} (hd : e ≤ n * (n - 1)) :
    log ((n * (n - 1)).choose e) ≤ (n : ℝ) * n * binEntropy (e / (n * n)) ∧
      (n : ℝ) * n * binEntropy (e / (n * n)) - log (1 + n * n) -
          e * (1 + log n) / ((n : ℝ) - 1) ≤
        log ((n * (n - 1)).choose e) := by
  have hAr : ((n * (n - 1) : ℕ) : ℝ) = 1 * (n * (n - 1)) := by
    rcases n with _ | n
    · simp
    · push_cast; ring
  have hst := stirling_binom hd
  rw [hAr] at hst
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have heA : (e : ℝ) ≤ 1 * (n * (n - 1)) := by rw [← hAr]; exact_mod_cast hd
  have hAB : 1 * ((n : ℝ) * (n - 1)) ≤ 1 * (n * n) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hmono := mul_binEntropy_div_le_mul_binEntropy_div he0 heA hAB
  simp only [one_mul] at hst hmono heA
  refine ⟨hst.2.trans hmono, ?_⟩
  have hlog1 : log ((n : ℝ) * (n - 1) + 1) ≤ log (1 + n * n) := by
    apply log_le_log (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rcases le_or_gt n 1 with hn | hn
  · have hc : n * (n - 1) = 0 := by
      rcases n with _ | _ | n
      · rfl
      · rfl
      · omega
    obtain rfl : e = 0 := by omega
    have h1 : 0 ≤ log (1 + (n : ℝ) * n) := log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [Nat.cast_zero, zero_div, binEntropy_zero, mul_zero, zero_mul, sub_zero,
      Nat.choose_zero_right, Nat.cast_one, log_one]
    linarith
  · have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hgap := ent_gap (κ := 1) (n := n) (m := e) (A := n * (n - 1)) (B := n * n)
      one_pos hn' (by ring) (by ring) he0 heA
    linarith [hst.1]

section Entropy

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (5)** (`eq:ss`): `S_g = ln Ω ≅ (1/2) ∑_rs n_r n_s H(e_rs / (n_r n_s))`, with
`(5) - ∑_rs ln (1 + n_r n_s) - ∑_r e_rr (1 + ln n_r) / (2 (n_r - 1)) ≤ S_g ≤ (5)`: the first error
term is Stirling's, the second that of the paper's `n_r² / 2` for `C(n_r, 2)` on the diagonal. The
parameters are those of a nonempty ensemble: `e_rs ≤ n_r n_s` and `e_rr ≤ n_r (n_r - 1)`. -/
theorem equation5 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ r s, r ≠ s → e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, e r r ≤ blockSize b r * (blockSize b r - 1)) :
    compactSimple (blockSize b) e - stirlingErrorSimple (blockSize b) e ≤ log (simpleCount b e) ∧
      log (simpleCount b e) ≤ compactSimple (blockSize b) e := by
  let : LinearOrder β := LinearOrder.lift' _ (Fintype.equivFin β).injective
  set n := blockSize b with hn
  have hcount := equation2 b he
  have hdiag2 : ∀ r, e r r / 2 ≤ (n r).choose 2 := by
    intro r
    rw [Nat.choose_two_right]
    exact Nat.div_le_div_right (hdiag r)
  have hpos1 : ∀ r, ∀ s ∈ univ.filter (· < r), ((n r * n s).choose (e r s) : ℝ) ≠ 0 := by
    intro r s hs
    have hs' : s < r := (mem_filter.mp hs).2
    exact_mod_cast (Nat.choose_pos (hoff r s hs'.ne')).ne'
  have hpos2 : ∀ r ∈ (univ : Finset β), (((n r).choose 2).choose (e r r / 2) : ℝ) ≠ 0 :=
    fun r _ => by exact_mod_cast (Nat.choose_pos (hdiag2 r)).ne'
  have hlog : log (simpleCount b e) =
      ∑ r, ∑ s with s < r, log ((n r * n s).choose (e r s) : ℝ) +
        ∑ r, log (((n r).choose 2).choose (e r r / 2) : ℝ) := by
    rw [hcount, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    rw [log_mul (prod_ne_zero_iff.mpr fun r _ => by
        rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos1 r))
      (prod_ne_zero_iff.mpr hpos2)]
    rw [log_prod (fun r _ => by rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos1 r)),
      log_prod hpos2]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, log_prod (hpos1 r)]
  set c : β → β → ℝ := fun r s => (n r * n s : ℝ) * binEntropy (e r s / (n r * n s)) with hc
  have hsym : ∀ r s, c r s = c s r := by
    intro r s; simp only [hc]; rw [he.1 r s, mul_comm (n r : ℝ)]
  have hsplit := ent_sum_symm c hsym
  have hcomp : compactSimple n e = (1 / 2) * ∑ r, ∑ s, c r s := rfl
  have hoffb : ∀ r, ∀ s ∈ univ.filter (· < r),
      c r s - log (1 + n r * n s) ≤ log ((n r * n s).choose (e r s) : ℝ) ∧
        log ((n r * n s).choose (e r s) : ℝ) ≤ c r s := fun r s hs =>
    ent_stirling_mul (n r) (n s) (e r s) (hoff r s (mem_filter.mp hs).2.ne')
  have hdb : ∀ r, log (((n r).choose 2).choose (e r r / 2) : ℝ) ≤ (1 / 2) * c r r ∧
      (1 / 2) * c r r - log (1 + n r * n r) - e r r * (1 + log (n r)) / (2 * ((n r : ℝ) - 1)) ≤
        log (((n r).choose 2).choose (e r r / 2) : ℝ) := fun r =>
    ent_diag_simple (he.2 r) (hdiag r)
  have S1 : ∑ r, ∑ s with s < r, log ((n r * n s).choose (e r s) : ℝ) ≤
      ∑ r, ∑ s with s < r, c r s :=
    sum_le_sum fun r _ => sum_le_sum fun s hs => (hoffb r s hs).2
  have S2 : ∑ r, log (((n r).choose 2).choose (e r r / 2) : ℝ) ≤ ∑ r, (1 / 2) * c r r :=
    sum_le_sum fun r _ => (hdb r).1
  have S3 : ∑ r, ∑ s with s < r, (c r s - log (1 + n r * n s)) ≤
      ∑ r, ∑ s with s < r, log ((n r * n s).choose (e r s) : ℝ) :=
    sum_le_sum fun r _ => sum_le_sum fun s hs => (hoffb r s hs).1
  have S4 : ∑ r, ((1 / 2) * c r r - log (1 + n r * n r) -
      e r r * (1 + log (n r)) / (2 * ((n r : ℝ) - 1))) ≤
        ∑ r, log (((n r).choose 2).choose (e r r / 2) : ℝ) :=
    sum_le_sum fun r _ => (hdb r).2
  have hlog0 : ∀ r s, 0 ≤ log (1 + (n r : ℝ) * n s) := fun r s =>
    log_nonneg (le_add_of_nonneg_right (by positivity))
  have S5 := ent_sum_lt_add_diag_le (fun r s => log (1 + (n r : ℝ) * n s)) hlog0
  simp only [sum_sub_distrib] at S3 S4
  rw [← mul_sum] at S2 S4
  rw [hlog, hcomp, hsplit, stirlingErrorSimple]
  constructor <;> linarith

end Entropy

section Expansion

variable [Fintype β]

/-- **Eq. (6)** (`eq:ss_expanded`): the right-hand side of Eq. (5) equals
`E - (1/2) ∑_rs e_rs ln (e_rs / (n_r n_s)) - (1/2) ∑_rs n_r n_s ∑_{l ≥ 1} (e_rs/(n_r n_s))^{l+1} /
(l (l+1))`. -/
theorem equation6 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactSimple n e =
      undirectedEdges e - (1 / 2) * edgeLogSum n e - (1 / 2) * densitySeriesSum n e := by
  have key : ∀ r s, (n r * n s : ℝ) * binEntropy (e r s / (n r * n s)) =
      (e r s : ℝ) - e r s * log (e r s / (n r * n s)) -
        (n r * n s : ℝ) * ∑' l : ℕ, ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s => ent_mul_binEntropy_div_eq_series (Nat.cast_nonneg _) (by exact_mod_cast h r s)
  simp only [compactSimple, undirectedEdges, edgeLogSum, densitySeriesSum, key, sum_sub_distrib]
  ring

/-- The last sum of Eq. (6) has terms of order `e_rs² / (n_r n_s)` (`claim:order_last`):
`e_rs² / (2 n_r n_s) ≤ n_r n_s ∑_{l ≥ 1} (e_rs/(n_r n_s))^{l+1} / (l (l+1)) ≤ e_rs² / (n_r n_s)`. -/
theorem order_last {nr ns ers : ℕ} (h : ers ≤ nr * ns) :
    (ers : ℝ) ^ 2 / (2 * (nr * ns)) ≤
        (nr * ns : ℝ) * ∑' l : ℕ, ((ers : ℝ) / (nr * ns)) ^ (l + 2) / ((l + 1) * (l + 2)) ∧
      (nr * ns : ℝ) * ∑' l : ℕ, ((ers : ℝ) / (nr * ns)) ^ (l + 2) / ((l + 1) * (l + 2)) ≤
        (ers : ℝ) ^ 2 / (nr * ns) := by
  rcases Nat.eq_zero_or_pos (nr * ns) with h0 | h0
  · obtain rfl : ers = 0 := by omega
    have h0' : (nr : ℝ) * ns = 0 := by exact_mod_cast h0
    simp [h0']
  · have hN : (0 : ℝ) < nr * ns := by exact_mod_cast h0
    have hx0 : 0 ≤ (ers : ℝ) / (nr * ns) := by positivity
    have hx1 : (ers : ℝ) / (nr * ns) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) hN.le
    have e1 : (ers : ℝ) ^ 2 / (2 * (nr * ns)) = (nr * ns) * (((ers : ℝ) / (nr * ns)) ^ 2 / 2) := by
      field_simp
    have e2 : (ers : ℝ) ^ 2 / (nr * ns) = (nr * ns) * ((ers : ℝ) / (nr * ns)) ^ 2 := by
      field_simp
    rw [e1, e2]
    exact ⟨mul_le_mul_of_nonneg_left (le_tsum_pow_div_mul_add_one hx0 hx1) hN.le,
      mul_le_mul_of_nonneg_left (tsum_pow_div_mul_add_one_le hx0 hx1) hN.le⟩

/-- **Eq. (7)** (`eq:sss`): dropping the last term of Eq. (6) changes the right-hand side of
Eq. (5) by at most `(1/2) ∑_rs e_rs² / (n_r n_s)`, and only upward. -/
theorem equation7 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactSimple n e ≤ sparseSimple n e ∧
      sparseSimple n e - (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) ≤
        compactSimple n e := by
  have h6 := equation6 n h
  have hlo : 0 ≤ densitySeriesSum n e :=
    sum_nonneg fun r _ => sum_nonneg fun s _ =>
      (div_nonneg (by positivity) (by positivity)).trans (order_last (h r s)).1
  have hhi : densitySeriesSum n e ≤ ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) :=
    sum_le_sum fun r _ => sum_le_sum fun s _ => (order_last (h r s)).2
  unfold sparseSimple
  constructor <;> linarith

/-- In "locally dense" ensembles Eq. (7) neglects important contributions (`claim:locally_dense`):
the dropped term is at least `(1/4) ∑_rs e_rs² / (n_r n_s)`, of the order of `n_r n_s` when the
densities `e_rs / (n_r n_s)` are not small. -/
theorem locally_dense (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    (1 / 4) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) ≤ sparseSimple n e - compactSimple n e := by
  have h6 := equation6 n h
  have hlo : ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (2 * (n r * n s)) ≤ densitySeriesSum n e :=
    sum_le_sum fun r _ => sum_le_sum fun s _ => (order_last (h r s)).1
  have e1 : ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (2 * (n r * n s)) =
      (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
    rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
    ring
  unfold sparseSimple
  linarith

/-- The second term of Eq. (7) as a Kullback–Leibler divergence (`claim:kl_ndc`, as in
Karrer and Newman): with `p_rs = e_rs / 2E` and `q_rs = n_r n_s / N²`,
`(1/2) ∑_rs e_rs ln (e_rs / (n_r n_s)) = E ∑_rs p_rs ln (p_rs / q_rs) - E ln (N² / 2E)`. -/
theorem kl_ndc (n : β → ℕ) {e : β → β → ℕ} (hn : ∀ r s, 0 < e r s → 0 < n r * n s) :
    (1 / 2) * edgeLogSum n e =
      undirectedEdges e *
          ∑ r, ∑ s, (e r s / (2 * undirectedEdges e)) *
            log ((e r s / (2 * undirectedEdges e)) /
              ((n r * n s : ℝ) / (∑ t, (n t : ℝ)) ^ 2)) -
        undirectedEdges e * log ((∑ t, (n t : ℝ)) ^ 2 / (2 * undirectedEdges e)) := by
  set E := undirectedEdges e with hE
  set N := ∑ t, (n t : ℝ) with hN
  have hE0 : 0 ≤ E := by rw [hE, undirectedEdges]; positivity
  rcases hE0.eq_or_lt with h0 | hEpos
  · -- no edges: every `e_rs` vanishes
    have hsum : ∑ r, ∑ s, e r s = 0 := by
      have : ((∑ r, ∑ s, e r s : ℕ) : ℝ) = 0 := by
        push_cast; rw [hE, undirectedEdges] at h0; linarith
      exact_mod_cast this
    have hall : ∀ r s, e r s = 0 := fun r s =>
      (sum_eq_zero_iff.mp ((sum_eq_zero_iff.mp hsum) r (mem_univ r))) s (mem_univ s)
    rw [← h0]
    simp [edgeLogSum, hall]
  · have key : ∀ r s,
        E * ((e r s / (2 * E)) * log ((e r s / (2 * E)) / ((n r * n s : ℝ) / N ^ 2))) =
          (1 / 2) * ((e r s : ℝ) * log (e r s / (n r * n s))) +
            (e r s : ℝ) / 2 * log (N ^ 2 / (2 * E)) := by
      intro r s
      rcases Nat.eq_zero_or_pos (e r s) with he0 | he0
      · simp [he0]
      · have hrs := hn r s he0
        have hr : 0 < n r := Nat.pos_of_mul_pos_right hrs
        have hs : 0 < n s := Nat.pos_of_mul_pos_left hrs
        have hrR : (0 : ℝ) < n r := by exact_mod_cast hr
        have hsR : (0 : ℝ) < n s := by exact_mod_cast hs
        have heR : (0 : ℝ) < e r s := by exact_mod_cast he0
        have hNpos : 0 < N := lt_of_lt_of_le hrR
          (single_le_sum (fun t _ => Nat.cast_nonneg (n t)) (mem_univ r))
        have hsplit : (e r s / (2 * E)) / ((n r * n s : ℝ) / N ^ 2) =
            (e r s / (n r * n s)) * (N ^ 2 / (2 * E)) := by
          field_simp
        rw [hsplit, log_mul (by positivity) (by positivity)]
        field_simp
    have hb : ∑ r, ∑ s, (e r s : ℝ) / 2 * log (N ^ 2 / (2 * E)) = E * log (N ^ 2 / (2 * E)) := by
      rw [hE, undirectedEdges]
      simp only [div_eq_mul_inv, sum_mul]
    simp_rw [mul_sum, key]
    simp only [sum_add_distrib]
    rw [hb, edgeLogSum, mul_sum]
    simp_rw [mul_sum]
    ring

/-- Eq. (9) is twice the right-hand side of Eq. (5) on the same matrix. -/
lemma compactDirected_eq_two_mul (n : β → ℕ) (e : β → β → ℕ) :
    compactDirected n e = 2 * compactSimple n e := by
  rw [compactDirected, compactSimple]
  ring

/-- `∑_rs e_rs` is twice `∑_rs e_rs / 2`. -/
lemma directedEdges_eq_two_mul (e : β → β → ℕ) : directedEdges e = 2 * undirectedEdges e := by
  rw [directedEdges, undirectedEdges]
  ring

/-- The directed form of Eq. (7) is twice the right-hand side of Eq. (7) on the same matrix. -/
lemma sparseDirected_eq_two_mul (n : β → ℕ) (e : β → β → ℕ) :
    sparseDirected n e = 2 * sparseSimple n e := by
  rw [sparseDirected, sparseSimple, directedEdges_eq_two_mul]
  ring

/-- The directed form of Eq. (6) (`claim:dir_variants`): the same expansion without the factor
`1/2`. Eq. (9) and `E = ∑_rs e_rs` are twice their undirected forms on the same matrix, and
Eq. (6) holds for every matrix, symmetric or not. -/
theorem equation6_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactDirected n e = directedEdges e - edgeLogSum n e - densitySeriesSum n e := by
  rw [compactDirected_eq_two_mul, directedEdges_eq_two_mul, equation6 n h]
  ring

/-- The directed form of Eq. (7) (`claim:dir_variants`): twice Eq. (7) on the same matrix. -/
theorem equation7_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactDirected n e ≤ sparseDirected n e ∧
      sparseDirected n e - ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) ≤ compactDirected n e := by
  have h7 := equation7 n h
  rw [compactDirected_eq_two_mul, sparseDirected_eq_two_mul]
  constructor <;> linarith [h7.1, h7.2]

end Expansion

section Directed

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (9)** (`eq:dss`), for the directed ensemble of Eq. (8) as printed:
`(9) - ∑_rs ln (1 + n_r n_s) ≤ S_g ≤ (9)` with `(9) = ∑_rs n_r n_s H(e_rs / (n_r n_s))`. -/
theorem equation9 (b : V → β) {e : β → β → ℕ}
    (h : ∀ r s, e r s ≤ blockSize b r * blockSize b s) :
    compactDirected (blockSize b) e - ∑ r, ∑ s, log (1 + blockSize b r * blockSize b s) ≤
        log (digraphCount b e) ∧
      log (digraphCount b e) ≤ compactDirected (blockSize b) e := by
  set n := blockSize b with hn
  have hpos : ∀ r, ∀ s ∈ (univ : Finset β), ((n r * n s).choose (e r s) : ℝ) ≠ 0 :=
    fun r s _ => by exact_mod_cast (Nat.choose_pos (h r s)).ne'
  have hlog : log (digraphCount b e) = ∑ r, ∑ s, log ((n r * n s).choose (e r s) : ℝ) := by
    rw [equation8 b e, Nat.cast_prod,
      log_prod (fun r _ => by rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos r))]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, log_prod (hpos r)]
  have hb : ∀ r s, _ := fun r s => ent_stirling_mul (n r) (n s) (e r s) (h r s)
  rw [hlog, compactDirected, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  exact ⟨sum_le_sum fun r _ => sum_le_sum fun s _ => (hb r s).1,
    sum_le_sum fun r _ => sum_le_sum fun s _ => (hb r s).2⟩

/-- **Eq. (9)** (`eq:dss`), for loopless directed graphs:
`(9) - ∑_rs ln (1 + n_r n_s) - ∑_r e_rr (1 + ln n_r) / (n_r - 1) ≤ S_g ≤ (9)`. -/
theorem equation9_loopless (b : V → β) {e : β → β → ℕ}
    (hoff : ∀ r s, r ≠ s → e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, e r r ≤ blockSize b r * (blockSize b r - 1)) :
    compactDirected (blockSize b) e - ∑ r, ∑ s, log (1 + blockSize b r * blockSize b s) -
          ∑ r, (e r r : ℝ) * (1 + log (blockSize b r)) / ((blockSize b r : ℝ) - 1) ≤
        log (looplessDigraphCount b e) ∧
      log (looplessDigraphCount b e) ≤ compactDirected (blockSize b) e := by
  set n := blockSize b with hn
  have hpos1 : ∀ r, ∀ s ∈ univ.filter (· ≠ r), ((n r * n s).choose (e r s) : ℝ) ≠ 0 := by
    intro r s hs
    have hs' : s ≠ r := (mem_filter.mp hs).2
    exact_mod_cast (Nat.choose_pos (hoff r s hs'.symm)).ne'
  have hpos2 : ∀ r ∈ (univ : Finset β), ((n r * (n r - 1)).choose (e r r) : ℝ) ≠ 0 :=
    fun r _ => by exact_mod_cast (Nat.choose_pos (hdiag r)).ne'
  have hlog : log (looplessDigraphCount b e) =
      ∑ r, ∑ s with s ≠ r, log ((n r * n s).choose (e r s) : ℝ) +
        ∑ r, log ((n r * (n r - 1)).choose (e r r) : ℝ) := by
    rw [equation8_loopless b e, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    rw [log_mul (prod_ne_zero_iff.mpr fun r _ => by
        rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos1 r))
      (prod_ne_zero_iff.mpr hpos2)]
    rw [log_prod (fun r _ => by rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos1 r)),
      log_prod hpos2]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, log_prod (hpos1 r)]
  set c : β → β → ℝ := fun r s => (n r * n s : ℝ) * binEntropy (e r s / (n r * n s)) with hc
  have hcomp : compactDirected n e = ∑ r, (∑ s with s ≠ r, c r s + c r r) := by
    rw [compactDirected]
    exact sum_congr rfl fun r _ => ent_sum_ne_add (c r) r
  have herr : ∑ r, ∑ s, log (1 + (n r : ℝ) * n s) =
      ∑ r, (∑ s with s ≠ r, log (1 + (n r : ℝ) * n s) + log (1 + (n r : ℝ) * n r)) :=
    sum_congr rfl fun r _ => ent_sum_ne_add (fun s => log (1 + (n r : ℝ) * n s)) r
  have hoffb : ∀ r, ∀ s ∈ univ.filter (· ≠ r),
      c r s - log (1 + n r * n s) ≤ log ((n r * n s).choose (e r s) : ℝ) ∧
        log ((n r * n s).choose (e r s) : ℝ) ≤ c r s := fun r s hs =>
    ent_stirling_mul (n r) (n s) (e r s) (hoff r s (mem_filter.mp hs).2.symm)
  have hdb : ∀ r, log ((n r * (n r - 1)).choose (e r r) : ℝ) ≤ c r r ∧
      c r r - log (1 + n r * n r) - e r r * (1 + log (n r)) / ((n r : ℝ) - 1) ≤
        log ((n r * (n r - 1)).choose (e r r) : ℝ) := fun r =>
    ent_diag_loopless (hdiag r)
  have S1 : ∑ r, ∑ s with s ≠ r, log ((n r * n s).choose (e r s) : ℝ) ≤
      ∑ r, ∑ s with s ≠ r, c r s :=
    sum_le_sum fun r _ => sum_le_sum fun s hs => (hoffb r s hs).2
  have S2 : ∑ r, log ((n r * (n r - 1)).choose (e r r) : ℝ) ≤ ∑ r, c r r :=
    sum_le_sum fun r _ => (hdb r).1
  have S3 : ∑ r, ∑ s with s ≠ r, (c r s - log (1 + n r * n s)) ≤
      ∑ r, ∑ s with s ≠ r, log ((n r * n s).choose (e r s) : ℝ) :=
    sum_le_sum fun r _ => sum_le_sum fun s hs => (hoffb r s hs).1
  have S4 : ∑ r, (c r r - log (1 + n r * n r) - e r r * (1 + log (n r)) / ((n r : ℝ) - 1)) ≤
      ∑ r, log ((n r * (n r - 1)).choose (e r r) : ℝ) :=
    sum_le_sum fun r _ => (hdb r).2
  simp only [sum_sub_distrib] at S3 S4
  simp only [sum_add_distrib] at hcomp herr
  rw [hlog, hcomp, herr]
  constructor <;> linarith

end Directed

end Peixoto2012
