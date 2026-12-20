module

public import Peixoto2012.HardConstraints.Probabilities
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Sec. V: the expansions of the probabilities of parallel edges and self-loops

For fixed degrees, as the number of half-edges grows: Eqs. (48), (49), (52), (56), (57), their
forms inside a block, and the law of the number of self-loops.

The paper obtains these expansions "by applying Stirling's approximation up to logarithmic terms,
i.e. `ln x! ≈ (x - 1/2) ln x - x`, and expanding the probabilities in powers of `1/e`". That form
is Stirling's for `ln Γ(x) = ln (x - 1)!` (for `ln x!` the factor is `x + 1/2`), and without its
remainder terms it does not control the errors `O(1/e³)` and `O(1/e²)` that the expansions claim.
Here each probability is an exact product of factors `1 + c/n + O(1/n²)` or `O(1/n)`, expanded with
error terms `O(1/n^q)`, and `ln (1 + y) = y + O(y²)` gives the logarithms: the same expansions in
powers of `1/e`, computed exactly. Inside a block, the law of the number `M` of pairs between the half-edges
of two vertices has no closed form; its expansion comes from its factorial moments
`E[(M)_j] = (a)_j (b)_j (2n - 2j - 1)!!/(2n - 1)!!` and from the Bonferroni inequalities
`|E[(M)₂] - 2 P(2)| ≤ E[(M)₃]` and `P(m) ≤ E[(M)₃]` for `m ≥ 3`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Asymptotics

/-! ### Powers of `1/n`, rational factors, products and logarithms -/

/-- `1/n^q = O(1/n^p)` for `p ≤ q`. -/
private theorem exp_pow_mono {p q : ℕ} (h : p ≤ q) :
    (fun n : ℕ => 1 / (n : ℝ) ^ q) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ p) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact one_div_pow_le_one_div_pow_of_le hn' h

/-- `(1/n^p)(1/n^q) = 1/n^(p + q)`. -/
private theorem exp_one_div_mul (p q : ℕ) :
    (fun n : ℕ => 1 / (n : ℝ) ^ p * (1 / (n : ℝ) ^ q)) = fun n : ℕ => 1 / (n : ℝ) ^ (p + q) := by
  funext n; rw [pow_add, one_div_mul_one_div]

/-- `1/n^p → 0` for `p > 0`. -/
private theorem exp_tendsto_pow (p : ℕ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ p) atTop (nhds 0) := by
  have := ((tendsto_pow_atTop (Nat.pos_iff_ne_zero.1 hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  exact this.congr (fun n => by simp)

/-- `1/n^p = O(1)`. -/
private theorem exp_pow_isBigO_one (p : ℕ) :
    (fun n : ℕ => 1 / (n : ℝ) ^ p) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  simpa using exp_pow_mono (Nat.zero_le p)

/-- A finite sum of functions `O(g)` is `O(g)`. -/
private theorem exp_sum {ι : Type*} (s : Finset ι) {A : ι → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i ∈ s, A i =O[atTop] g) : (fun n => ∑ i ∈ s, A i n) =O[atTop] g :=
  (IsBigO.sum h).congr_left (fun n => Finset.sum_apply n s A)

/-- Eventually `n > 0` and `a n + d ≥ a n/2`, for `a > 0`. -/
private theorem exp_ev_lin (a d : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ a * n / 2 ≤ a * n + d := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * |d| / a + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ 2 * |d| / a := by positivity
  refine ⟨by linarith, ?_⟩
  have h2 : 2 * |d| ≤ a * n := by
    have h3 : 2 * |d| / a ≤ n := by linarith
    have := (div_le_iff₀ ha).1 h3
    linarith [mul_comm a (n : ℝ)]
  have := neg_abs_le d
  linarith

/-- `1/(a n + d) = O(1/n)` for `a > 0`. -/
private theorem exp_inv_lin (a d : ℝ) (ha : 0 < a) :
    (fun n : ℕ => 1 / (a * n + d)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) := by
  refine IsBigO.of_bound (2 / a) ?_
  filter_upwards [exp_ev_lin a d ha] with n ⟨hpos, h1⟩
  have h2 : 0 < a * n / 2 := by positivity
  have h3 : 0 < a * n + d := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 h3),
    abs_of_pos (by positivity : (0:ℝ) < 1 / (n : ℝ) ^ 1), pow_one]
  calc 1 / (a * n + d) ≤ 1 / (a * n / 2) := one_div_le_one_div_of_le h2 h1
    _ = 2 / a * (1 / n) := by field_simp

/-- `1/(a n + d) - 1/(a n) = O(1/n²)` for `a > 0`. -/
private theorem exp_inv_lin_sub (a d : ℝ) (ha : 0 < a) :
    (fun n : ℕ => 1 / (a * n + d) - 1 / (a * n)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  have h1 := (exp_inv_lin a d ha).const_mul_left (-d / a)
  have h2 := h1.mul (isBigO_refl (fun n : ℕ => 1 / (n : ℝ) ^ 1) atTop)
  rw [exp_one_div_mul] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [exp_ev_lin a d ha] with n ⟨hpos, h1⟩
  have h3 : a * n + d ≠ 0 := by
    have : 0 < a * n / 2 := by positivity
    linarith
  have ha' : a ≠ 0 := ha.ne'
  have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
  field_simp
  ring

/-- The factor `(a n + c)/(a n + d) = 1 + (c - d)/(a n) + O(1/n²)`. -/
private theorem exp_factor (a c d : ℝ) (ha : 0 < a) :
    (fun n : ℕ => (a * n + c) / (a * n + d) - 1 - (c - d) / (a * n)) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  have h := (exp_inv_lin_sub a d ha).const_mul_left (c - d)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [exp_ev_lin a d ha] with n ⟨hpos, h1⟩
  have h3 : a * n + d ≠ 0 := by
    have : 0 < a * n / 2 := by positivity
    linarith
  have ha' : a ≠ 0 := ha.ne'
  have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
  field_simp
  ring

/-- `c/(a n) = O(1/n)` for `a > 0`. -/
private theorem exp_inv_lin' (a c : ℝ) (ha : 0 < a) :
    (fun n : ℕ => c / (a * n)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) := by
  have := (exp_inv_lin a 0 ha).const_mul_left c
  refine this.congr (fun n => ?_) (fun n => rfl)
  simp [div_eq_mul_inv]

/-- The factor `(a n + c)/(a n + d) = 1 + O(1/n)`. -/
private theorem exp_factor_one (a c d : ℝ) (ha : 0 < a) :
    (fun n : ℕ => (a * n + c) / (a * n + d) - 1) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) := by
  refine (((exp_factor a c d ha).trans (exp_pow_mono (by norm_num))).add
    (exp_inv_lin' a (c - d) ha)).congr (fun n => ?_) (fun n => rfl)
  ring

/-- `1/((a n + c)(a n + d)) - 1/(a n)² = O(1/n³)`. -/
private theorem exp_inv_mul_sub (a c d : ℝ) (ha : 0 < a) :
    (fun n : ℕ => 1 / ((a * n + c) * (a * n + d)) - 1 / (a * n) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have h1 := (exp_inv_lin_sub a c ha).mul (exp_inv_lin a d ha)
  have h2 := (exp_inv_lin' a 1 ha).mul (exp_inv_lin_sub a d ha)
  rw [exp_one_div_mul] at h1 h2
  refine (h1.add h2).congr (fun n => ?_) (fun n => rfl)
  simp only [one_div, mul_inv, sq]
  ring

/-- The product of factors `1 + g_j + O(1/n²)` with `g_j = O(1/n)` is `1 + ∑ g_j + O(1/n²)`. -/
private theorem exp_prod_expand {ι : Type*} (s : Finset ι) (f g : ι → ℕ → ℝ)
    (hfg : ∀ j ∈ s, (fun n => f j n - 1 - g j n) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2))
    (hg : ∀ j ∈ s, g j =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1)) :
    (fun n => ∏ j ∈ s, f j n - 1 - ∑ j ∈ s, g j n) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero (E' := ℝ) _ _
  | insert i s hi ih =>
    have hR := ih (fun j hj => hfg j (mem_insert_of_mem hj))
      (fun j hj => hg j (mem_insert_of_mem hj))
    have hr := hfg i (mem_insert_self i s)
    have hgi := hg i (mem_insert_self i s)
    have hG : (fun n => ∑ j ∈ s, g j n) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) :=
      exp_sum s (fun j hj => hg j (mem_insert_of_mem hj))
    have hP : (fun n => ∏ j ∈ s, f j n) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      have := ((isBigO_refl (fun _ : ℕ => (1 : ℝ)) atTop).add
        (hG.trans (exp_pow_isBigO_one 1))).add (hR.trans (exp_pow_isBigO_one 2))
      refine this.congr (fun n => ?_) (fun n => rfl)
      ring
    have t1 := hr.mul hP
    have t2 := hgi.mul hG
    have t3 := (hgi.trans (exp_pow_isBigO_one 1)).mul hR
    rw [exp_one_div_mul] at t2
    simp only [mul_one, one_mul] at t1 t3
    refine (((t1.add hR).add t2).add t3).congr (fun n => ?_) (fun n => rfl)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    ring

/-- First order: a product of factors `1 + O(1/n)` is `1 + O(1/n)`. -/
private theorem exp_prod_one {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ j ∈ s, (fun n => f j n - 1) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1)) :
    (fun n => ∏ j ∈ s, f j n - 1) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) := by
  have h := exp_prod_expand s f (fun j n => f j n - 1)
    (fun j _ => (isBigO_zero (E' := ℝ) _ _).congr_left (fun n => by ring)) hf
  have hG : (fun n => ∑ j ∈ s, (f j n - 1)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) :=
    exp_sum s hf
  refine ((h.trans (exp_pow_mono (by norm_num))).add hG).congr (fun n => ?_) (fun n => rfl)
  ring

/-- `|log x - (x - 1)| ≤ 2 (x - 1)²` for `|x - 1| ≤ 1/2`. -/
private theorem exp_abs_log_sub_le {x : ℝ} (hx : |x - 1| ≤ 1 / 2) :
    |log x - (x - 1)| ≤ 2 * (x - 1) ^ 2 := by
  rw [abs_le] at hx
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hx0
  have h2 := Real.one_sub_inv_le_log_of_pos hx0
  have h3 : x⁻¹ ≤ 1 - (x - 1) + 2 * (x - 1) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hx0]
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- From `f = 1 + g + O(h)` with `f - 1 = O(u)`, `u → 0` and `u² = O(h)`: `log f = g + O(h)`. -/
private theorem exp_log_expand {f g h u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0))
    (hf : (fun n => f n - 1) =O[atTop] u) (hfg : (fun n => f n - 1 - g n) =O[atTop] h)
    (hu2 : (fun n => u n ^ 2) =O[atTop] h) : (fun n => log (f n) - g n) =O[atTop] h := by
  have h0 : Tendsto (fun n => f n - 1) atTop (nhds 0) := hf.trans_tendsto hu
  have hev : ∀ᶠ n in atTop, |f n - 1| ≤ 1 / 2 := by
    have := (Metric.tendsto_nhds.1 h0) (1 / 2) (by norm_num)
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  have key : (fun n => log (f n) - (f n - 1)) =O[atTop] (fun n => (f n - 1) ^ 2) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f n - 1))]
    exact exp_abs_log_sub_le hn
  have hsq : (fun n => (f n - 1) ^ 2) =O[atTop] (fun n => u n ^ 2) := hf.pow 2
  refine ((key.trans (hsq.trans hu2)).add hfg).congr (fun n => ?_) (fun n => rfl)
  ring

/-! ### Laws of the number of pairs between two vertices, to the order `1/n³` -/

/-- A sum over `range (a + 1)` of a function vanishing beyond `a`, split at `3`. -/
private theorem exp_sum_split3 (f : ℕ → ℝ) (a : ℕ) (hf : ∀ m, a < m → f m = 0) :
    ∑ m ∈ range (a + 1), f m = f 0 + f 1 + f 2 + ∑ x ∈ range a, f (x + 3) := by
  have h1 : ∑ m ∈ range (a + 3), f m = ∑ m ∈ range (a + 1), f m := by
    rw [sum_range_succ, sum_range_succ, hf (a + 1) (by omega), hf (a + 2) (by omega)]
    ring
  rw [← h1, sum_range_succ', sum_range_succ', sum_range_succ']
  ring

/-- A sum over `range (a + 1)` of a function vanishing beyond `a`, split at `2`. -/
private theorem exp_sum_split2 (f : ℕ → ℝ) (a : ℕ) (hf : ∀ m, a < m → f m = 0) :
    ∑ m ∈ range (a + 1), f m = f 0 + f 1 + ∑ x ∈ range a, f (x + 2) := by
  have h1 : ∑ m ∈ range (a + 2), f m = ∑ m ∈ range (a + 1), f m := by
    rw [sum_range_succ, hf (a + 1) (by omega)]
    ring
  rw [← h1, sum_range_succ', sum_range_succ']
  ring

/-- The expansion of a law of the number of pairs to the order `1/n³`: if `P(2) = v + O(1/n³)`
and `P(m) = O(1/n³)` for `m ≥ 3`, then `ln [P(0) + P(1)] = -v + O(1/n³)` and
`ln ∑_m m! P(m) = v + O(1/n³)`. -/
private theorem exp_assembly (P : ℕ → ℕ → ℝ) (a : ℕ) (v : ℕ → ℝ)
    (hsum : ∀ᶠ n in atTop, ∑ m ∈ range (a + 1), P n m = 1)
    (hzero : ∀ n m, a < m → P n m = 0)
    (h2 : (fun n => P n 2 - v n) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3))
    (h3 : ∀ m, 3 ≤ m → (fun n => P n m) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3))
    (hv : v =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2)) :
    (fun n => log (P n 0 + P n 1) + v n) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) ∧
      (fun n => log (∑ m ∈ range (a + 1), (m.factorial : ℝ) * P n m) - v n) =O[atTop]
        (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have hR : (fun n => ∑ x ∈ range a, P n (x + 3)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    exp_sum _ (fun x _ => h3 (x + 3) (by omega))
  have hR' : (fun n => ∑ x ∈ range a, ((x + 3).factorial : ℝ) * P n (x + 3)) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    exp_sum _ (fun x _ => (h3 (x + 3) (by omega)).const_mul_left _)
  have h01 : (fun n => P n 0 + P n 1 - 1 + v n) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
    refine (h2.neg_left.sub hR).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsum] with n hn
    rw [exp_sum_split3 _ a (hzero n)] at hn
    linarith
  have hfac : (fun n => ∑ m ∈ range (a + 1), (m.factorial : ℝ) * P n m - 1 - v n) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
    refine ((h01.add (h2.const_mul_left 2)).add hR').congr (fun n => ?_) (fun n => rfl)
    rw [exp_sum_split3 (fun m => (m.factorial : ℝ) * P n m) a
      (fun m hm => by simp [hzero n m hm])]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, one_mul]
    ring
  have hu : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (nhds 0) := exp_tendsto_pow 2 (by norm_num)
  have hu2 : (fun n : ℕ => (1 / (n : ℝ) ^ 2) ^ 2) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    (exp_pow_mono (by norm_num : 3 ≤ 4)).congr_left (fun n => by ring)
  have h3' : (fun n : ℕ => 1 / (n : ℝ) ^ 3) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    exp_pow_mono (by norm_num)
  constructor
  · have := exp_log_expand (f := fun n => P n 0 + P n 1) (g := fun n => -v n) hu
      (((h01.trans h3').sub hv).congr_left (fun n => by ring))
      (h01.congr_left (fun n => by ring)) hu2
    exact this.congr_left (fun n => by ring)
  · exact exp_log_expand hu (((hfac.trans h3').add hv).congr_left (fun n => by ring)) hfac hu2

/-! ### The hypergeometric law (36) as a product -/

/-- Vandermonde's identity: the hypergeometric law (36) sums to one. -/
private theorem exp_hyper_sum (n a b : ℕ) (h : a + b ≤ n) :
    ∑ m ∈ range (a + 1), hypergeomProb n a b m = 1 := by
  unfold hypergeomProb
  rw [sum_congr rfl (fun m hm => ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hm))), ← sum_div]
  have hV := Nat.add_choose_eq b (n - b) a
  rw [Nat.add_sub_cancel' (by omega), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hV
  have hpos : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_one_iff_eq hpos.ne']
  exact_mod_cast hV.symm

/-- The hypergeometric law (36) vanishes beyond `a`. -/
private theorem exp_hyper_zero (n a b m : ℕ) (h : a < m) : hypergeomProb n a b m = 0 := by
  unfold hypergeomProb
  exact ite_eq_right (by omega)

/-- `C(N, r) = (N)_r / r!`. -/
private theorem exp_cast_choose (N r : ℕ) :
    (N.choose r : ℝ) = (N.descFactorial r : ℝ) / r.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- The ratio `C(N - c, r)/C(N, r) = ∏_{i<r} (N - c - i)/(N - i)`. -/
private theorem exp_choose_ratio (N c r : ℕ) (h : c + r ≤ N) :
    ((N - c).choose r : ℝ) / N.choose r = ∏ i ∈ range r, (((N : ℝ) - c - i) / ((N : ℝ) - i)) := by
  rw [exp_cast_choose, exp_cast_choose, prod_div_distrib, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range]
  have h1 : (r.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ∏ i ∈ range r, ((N : ℝ) - i) ≠ 0 := prod_ne_zero_iff.2 fun i hi => by
    have : (i : ℝ) < N := by exact_mod_cast (by have := mem_range.1 hi; omega : i < N)
    linarith
  push_cast
  rw [prod_congr rfl (fun i hi => by
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega), Nat.cast_sub (by omega)] :
      ∀ i ∈ range r, (((N - c - i : ℕ)) : ℝ) = (N : ℝ) - c - i),
    prod_congr rfl (fun i hi => by
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)] :
      ∀ i ∈ range r, (((N - i : ℕ)) : ℝ) = (N : ℝ) - i)]
  field_simp

/-- The hypergeometric law (36) as a product, for `a = l + m` and `n > a + b`. -/
private theorem exp_hyper_eq (l m b n : ℕ) (hn : l + m + b + 1 ≤ n) :
    hypergeomProb n (l + m) b m = (b.choose m : ℝ) * ((l + m).factorial / l.factorial : ℝ) *
      (∏ i ∈ range l, (((n : ℝ) - b - i) / ((n : ℝ) - i))) *
      ∏ i ∈ range m, (1 / ((n : ℝ) - l - i)) := by
  unfold hypergeomProb
  rw [ite_eq_left (by omega), Nat.add_sub_cancel, exp_cast_choose (n - b) l,
    exp_cast_choose n (l + m), prod_div_distrib, prod_div_distrib, prod_const_one,
    Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range, prod_range_add]
  push_cast
  rw [prod_congr rfl (fun i hi => by
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega), Nat.cast_sub (by omega)] :
      ∀ i ∈ range l, (((n - b - i : ℕ)) : ℝ) = (n : ℝ) - b - i),
    prod_congr rfl (fun i hi => by
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)] :
      ∀ i ∈ range l, (((n - i : ℕ)) : ℝ) = (n : ℝ) - i),
    prod_congr rfl (fun i hi => by
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]; push_cast; ring :
      ∀ i ∈ range m, (((n - (l + i) : ℕ)) : ℝ) = (n : ℝ) - l - i)]
  have h1 : ∏ i ∈ range l, ((n : ℝ) - i) ≠ 0 := prod_ne_zero_iff.2 fun i hi => by
    have : (i : ℝ) < n := by exact_mod_cast (by have := mem_range.1 hi; omega : i < n)
    linarith
  have h2 : ∏ i ∈ range m, ((n : ℝ) - l - i) ≠ 0 := prod_ne_zero_iff.2 fun i hi => by
    have : (l : ℝ) + i < n := by exact_mod_cast (by have := mem_range.1 hi; omega : l + i < n)
    linarith
  have h3 : ((l + m).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `∏_{i<l} (n - b - i)/(n - i) = 1 + O(1/n)`. -/
private theorem exp_hyper_F (l b : ℕ) :
    (fun n : ℕ => ∏ i ∈ range l, (((n : ℝ) - b - i) / ((n : ℝ) - i)) - 1) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 1) :=
  exp_prod_one _ _ (fun i _ => (exp_factor_one 1 (-(b : ℝ) - i) (-(i : ℝ)) one_pos).congr_left
    (fun n => by simp only [one_mul]; ring_nf))

/-- A function `1 + O(1/n)` is `O(1)`. -/
private theorem exp_bounded_of_one {f : ℕ → ℝ}
    (h : (fun n => f n - 1) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1)) :
    f =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
  ((h.trans (exp_pow_isBigO_one 1)).add (isBigO_refl (fun _ : ℕ => (1 : ℝ)) atTop)).congr_left
    (fun n => by ring)

/-- `P(m) = O(1/n^m)` for the hypergeometric law (36). -/
private theorem exp_hyper_small (a b m : ℕ) :
    (fun n => hypergeomProb n a b m) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ m) := by
  by_cases hm : m ≤ a
  · obtain ⟨l, rfl⟩ : ∃ l, a = l + m := ⟨a - m, by omega⟩
    have hG : (fun n : ℕ => ∏ i ∈ range m, (1 / ((n : ℝ) - l - i))) =O[atTop]
        (fun n : ℕ => 1 / (n : ℝ) ^ m) := by
      have := IsBigO.finsetProd (s := range m) (f := fun i (n : ℕ) => 1 / ((n : ℝ) - l - i))
        (g := fun _ (n : ℕ) => 1 / (n : ℝ) ^ 1) (fun i _ =>
          (exp_inv_lin 1 (-(l : ℝ) - i) one_pos).congr_left
            (fun n => by simp only [one_mul]; ring_nf))
      refine this.congr_right (fun n => ?_)
      rw [prod_const, card_range, pow_one, one_div_pow]
    have := ((exp_bounded_of_one (exp_hyper_F l b)).const_mul_left
      ((b.choose m : ℝ) * ((l + m).factorial / l.factorial : ℝ))).mul hG
    simp only [one_mul] at this
    refine this.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (l + m + b + 1)] with n hn
    rw [exp_hyper_eq l m b n hn]
  · refine (isBigO_zero (E' := ℝ) _ _).congr_left (fun n => ?_)
    rw [exp_hyper_zero n a b m (by omega)]

/-- `P(2) = 2 C(a, 2) C(b, 2)/n² + O(1/n³)` for the hypergeometric law (36). -/
private theorem exp_hyper_two (a b : ℕ) :
    (fun n => hypergeomProb n a b 2 - 2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  by_cases ha : 2 ≤ a
  · obtain ⟨l, rfl⟩ : ∃ l, a = l + 2 := ⟨a - 2, by omega⟩
    have hQ := exp_inv_mul_sub 1 (-(l : ℝ)) (-(l : ℝ) - 1) one_pos
    have hQ' := exp_inv_lin_sub 1 (-(l : ℝ) - 1) one_pos
    have hQ1 : (fun n : ℕ => 1 / ((1 * (n : ℝ) + -(l : ℝ)) * (1 * n + (-(l : ℝ) - 1)))) =O[atTop]
        (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
      have := (exp_inv_lin 1 (-(l : ℝ)) one_pos).mul (exp_inv_lin 1 (-(l : ℝ) - 1) one_pos)
      rw [exp_one_div_mul] at this
      exact this.congr_left (fun n => by rw [one_div_mul_one_div])
    have hF := exp_hyper_F l b
    have t1 := hF.mul hQ1
    rw [exp_one_div_mul] at t1
    have := (t1.add hQ).const_mul_left (2 * (((l + 2).choose 2 : ℕ) * (b.choose 2 : ℕ) : ℝ))
    refine this.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (l + 2 + b + 1)] with n hn
    rw [exp_hyper_eq l 2 b n hn]
    have hn' : (l : ℝ) + 2 < n := by exact_mod_cast (by omega : l + 2 < n)
    have hfac : ((l + 2).factorial : ℝ) / l.factorial = 2 * ((l + 2).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hfac, prod_range_succ, prod_range_one,
      show (1 * (n : ℝ) + -(l : ℝ)) * (1 * n + (-(l : ℝ) - 1)) = (n - l) * (n - l - 1) by ring,
      show 1 * (n : ℝ) = n by ring]
    generalize (∏ i ∈ range l, (((n : ℝ) - b - i) / ((n : ℝ) - i))) = P
    have h1 : (n : ℝ) - l ≠ 0 := by linarith
    have h2 : (n : ℝ) - l - 1 ≠ 0 := by linarith
    have h3 : (n : ℝ) ≠ 0 := by linarith
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero]
    field_simp
    ring
  · have h0 : a.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    refine (isBigO_zero (E' := ℝ) _ _).congr_left (fun n => ?_)
    rw [exp_hyper_zero n a b 2 (by omega), h0]
    simp

/-- **Eq. (48)** (`eq:lnp01`): for fixed numbers `a`, `b` of half-edges,
`ln [P(0) + P(1)] = -(2/n²) C(a, 2) C(b, 2) + O(1/n³)` as the number `n` of half-edges grows.

Departure from the paper: the expansion is computed on the exact product of factors, not through
Stirling's approximation as printed (see the module docstring). -/
theorem equation48 (a b : ℕ) :
    (fun n : ℕ => log (hypergeomProb n a b 0 + hypergeomProb n a b 1) +
        2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have hv : (fun n : ℕ => 2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    ((isBigO_refl (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop).const_mul_left
      (2 * (a.choose 2 * b.choose 2 : ℝ))).congr_left (fun n => by ring)
  exact (exp_assembly (fun n m => hypergeomProb n a b m) a _
    (eventually_ge_atTop (a + b) |>.mono fun n hn => exp_hyper_sum n a b hn)
    (fun n m hm => exp_hyper_zero n a b m hm) (exp_hyper_two a b)
    (fun m hm => (exp_hyper_small a b m).trans (exp_pow_mono hm)) hv).1

/-! ### Pairings containing given pairs, and the number of pairs between two sets of half-edges -/

/-- `(M + 2j)!! = M!! (M + 2) (M + 4) ⋯ (M + 2j)`. -/
private theorem exp_doubleFactorial_add (M j : ℕ) :
    (M + 2 * j).doubleFactorial = M.doubleFactorial * ∏ i ∈ range j, (M + 2 + 2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show M + 2 * (j + 1) = (M + 2 * j) + 2 by ring, Nat.doubleFactorial_add_two, ih,
      prod_range_succ]
    ring

section pairings
open Equiv

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
/-- A pairing is an involution. -/
private theorem exp_pairing_apply {σ : Perm T} (hσ : IsPairing σ) (z : T) : σ (σ z) = z := by
  have := congrArg (fun p : Perm T => p z) hσ.1
  simpa [Perm.mul_apply] using this

omit [Fintype T] [DecidableEq T] in
/-- A pairing that pairs `x` with `y` maps the other elements among themselves. -/
private theorem exp_restrict_iff {x y : T} {σ : Perm T} (hσ : IsPairing σ ∧ σ x = y) (z : T) :
    (σ z ≠ x ∧ σ z ≠ y) ↔ (z ≠ x ∧ z ≠ y) := by
  have hy : σ y = x := by rw [← hσ.2]; exact exp_pairing_apply hσ.1 x
  have h1 : σ z = x ↔ z = y := by rw [← hy]; exact σ.injective.eq_iff
  have h2 : σ z = y ↔ z = x := by rw [← hσ.2]; exact σ.injective.eq_iff
  rw [Ne, Ne, h1, h2]
  tauto

omit [Fintype T] in
/-- The pairing of the other elements, extended by the pair `{x, y}`. -/
private theorem exp_extend_apply {x y : T} (τ : Perm {z : T // z ≠ x ∧ z ≠ y}) (z : T) :
    (swap x y * Perm.ofSubtype τ) z =
      if h : z ≠ x ∧ z ≠ y then (τ ⟨z, h⟩ : T) else if z = x then y else x := by
  rw [Perm.mul_apply]
  by_cases h : z ≠ x ∧ z ≠ y
  · rw [dite_eq_left h, Perm.ofSubtype_apply_of_mem τ h]
    exact swap_apply_of_ne_of_ne (τ ⟨z, h⟩).2.1 (τ ⟨z, h⟩).2.2
  · rw [dite_eq_right h, Perm.ofSubtype_apply_of_not_mem τ h]
    by_cases hz : z = x
    · subst hz; simp
    · have hzy : z = y := by tauto
      subst hzy; simp [hz]

omit [Fintype T] in
/-- Extending a pairing of the other elements by the pair `{x, y}` gives a pairing that
pairs `x` with `y`. -/
private theorem exp_extend_pairing {x y : T} (hxy : x ≠ y) {τ : Perm {z : T // z ≠ x ∧ z ≠ y}}
    (hτ : IsPairing τ) : IsPairing (swap x y * Perm.ofSubtype τ) ∧
      (swap x y * Perm.ofSubtype τ) x = y := by
  have hx : (swap x y * Perm.ofSubtype τ) x = y := by
    rw [exp_extend_apply]; simp
  have hy : (swap x y * Perm.ofSubtype τ) y = x := by
    rw [exp_extend_apply]; simp [hxy.symm]
  refine ⟨⟨?_, ?_⟩, hx⟩
  · refine Perm.ext fun z => ?_
    rw [Perm.mul_apply, Perm.one_apply]
    by_cases h : z ≠ x ∧ z ≠ y
    · have h1 : (swap x y * Perm.ofSubtype τ) z = (τ ⟨z, h⟩ : T) := by
        rw [exp_extend_apply, dite_eq_left h]
      rw [h1, exp_extend_apply, dite_eq_left (τ ⟨z, h⟩).2]
      simp only [Subtype.coe_eta]
      exact congrArg Subtype.val (exp_pairing_apply hτ ⟨z, h⟩)
    · by_cases hz : z = x
      · subst hz; rw [hx, hy]
      · have hzy : z = y := by tauto
        subst hzy; rw [hy, hx]
  · intro z
    by_cases h : z ≠ x ∧ z ≠ y
    · rw [exp_extend_apply, dite_eq_left h]
      intro h'
      exact hτ.2 ⟨z, h⟩ (Subtype.ext h')
    · by_cases hz : z = x
      · subst hz; rw [hx]; exact hxy.symm
      · have hzy : z = y := by tauto
        subst hzy; rw [hy]; exact hxy

/-- The pairings of `T` that pair `x` with `y` are the pairings of the other elements. -/
private def exp_fixEquiv {x y : T} (hxy : x ≠ y) :
    {σ : Perm T // IsPairing σ ∧ σ x = y} ≃ {τ : Perm {z : T // z ≠ x ∧ z ≠ y} // IsPairing τ} where
  toFun σ := ⟨σ.1.subtypePerm (exp_restrict_iff σ.2), by
    refine ⟨Perm.ext fun z => Subtype.ext ?_, fun z h => σ.2.1.2 z (congrArg Subtype.val h)⟩
    rw [Perm.mul_apply]
    simp only [Perm.subtypePerm_apply, Perm.one_apply]
    exact exp_pairing_apply σ.2.1 z⟩
  invFun τ := ⟨swap x y * Perm.ofSubtype τ.1, exp_extend_pairing hxy τ.2⟩
  left_inv := by
    rintro ⟨σ, hσ⟩
    refine Subtype.ext (Perm.ext fun z => ?_)
    have hy : σ y = x := by rw [← hσ.2]; exact exp_pairing_apply hσ.1 x
    simp only
    rw [exp_extend_apply]
    by_cases h : z ≠ x ∧ z ≠ y
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]
      by_cases hz : z = x
      · subst hz; rw [ite_eq_left rfl, hσ.2]
      · have hzy : z = y := by tauto
        subst hzy; rw [ite_eq_right hz, hy]
  right_inv τ := by
    refine Subtype.ext (Perm.ext fun z => Subtype.ext ?_)
    simp only [Perm.subtypePerm_apply]
    rw [exp_extend_apply, dite_eq_left z.2]

omit [Fintype T] in
/-- The restriction of a pairing to the other elements agrees with the pairing. -/
private theorem exp_fixEquiv_apply {x y : T} (hxy : x ≠ y)
    (σ : {σ : Perm T // IsPairing σ ∧ σ x = y}) (z : {z : T // z ≠ x ∧ z ≠ y}) :
    ((exp_fixEquiv hxy σ).1 z : T) = σ.1 z := rfl

end pairings

open Equiv in
/-- The pairings of a set of even size `N` that contain `j` given disjoint pairs number
`(N - 2j - 1)!!`. -/
private theorem exp_card_fix (j : ℕ) : ∀ {T : Type} [Fintype T] [DecidableEq T] (x y : Fin j → T),
    Function.Injective (Sum.elim x y) → Even (Fintype.card T) →
    Nat.card {σ : Perm T // IsPairing σ ∧ ∀ i, σ (x i) = y i} =
      (Fintype.card T - 2 * j - 1).doubleFactorial := by
  induction j with
  | zero =>
    intro T _ _ x y _ hT
    simp only [IsEmpty.forall_iff, and_true, mul_zero, Nat.sub_zero]
    exact equation38_diag hT
  | succ j ih =>
    intro T _ _ x y hinj hT
    have hxy : x 0 ≠ y 0 := fun h => by
      have := hinj (a₁ := Sum.inl 0) (a₂ := Sum.inr 0) h
      simp at this
    have hx' : ∀ i : Fin j, x i.succ ≠ x 0 ∧ x i.succ ≠ y 0 := fun i => by
      constructor
      · intro h
        have := hinj (a₁ := Sum.inl i.succ) (a₂ := Sum.inl 0) h
        simp at this
      · intro h
        have := hinj (a₁ := Sum.inl i.succ) (a₂ := Sum.inr 0) h
        simp at this
    have hy' : ∀ i : Fin j, y i.succ ≠ x 0 ∧ y i.succ ≠ y 0 := fun i => by
      constructor
      · intro h
        have := hinj (a₁ := Sum.inr i.succ) (a₂ := Sum.inl 0) h
        simp at this
      · intro h
        have := hinj (a₁ := Sum.inr i.succ) (a₂ := Sum.inr 0) h
        simp at this
    let x' : Fin j → {z : T // z ≠ x 0 ∧ z ≠ y 0} := fun i => ⟨x i.succ, hx' i⟩
    let y' : Fin j → {z : T // z ≠ x 0 ∧ z ≠ y 0} := fun i => ⟨y i.succ, hy' i⟩
    have hinj' : Function.Injective (Sum.elim x' y') := by
      rintro (a | a) (b | b) hab <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, x', y'] at hab
      · have := hinj (a₁ := Sum.inl a.succ) (a₂ := Sum.inl b.succ) hab
        simpa using this
      · have := hinj (a₁ := Sum.inl a.succ) (a₂ := Sum.inr b.succ) hab
        simp at this
      · have := hinj (a₁ := Sum.inr a.succ) (a₂ := Sum.inl b.succ) hab
        simp at this
      · have := hinj (a₁ := Sum.inr a.succ) (a₂ := Sum.inr b.succ) hab
        simpa using this
    have h2 : 2 ≤ Fintype.card T := by
      have := Finset.card_le_univ ({x 0, y 0} : Finset T)
      rwa [card_pair hxy] at this
    have hcard : Fintype.card {z : T // z ≠ x 0 ∧ z ≠ y 0} = Fintype.card T - 2 := by
      rw [Fintype.card_subtype]
      have : (univ.filter fun z : T => z ≠ x 0 ∧ z ≠ y 0) = univ \ {x 0, y 0} := by
        ext z; simp
      rw [this, card_sdiff_of_subset (subset_univ _), card_pair hxy, card_univ]
    have hT' : Even (Fintype.card {z : T // z ≠ x 0 ∧ z ≠ y 0}) := by
      rw [hcard]; obtain ⟨r, hr⟩ := hT; exact ⟨r - 1, by omega⟩
    have IH := ih x' y' hinj' hT'
    rw [hcard] at IH
    have e1 : {σ : Perm T // IsPairing σ ∧ ∀ i, σ (x i) = y i} ≃
        {σ : Perm T // (IsPairing σ ∧ σ (x 0) = y 0) ∧ ∀ i : Fin j, σ (x i.succ) = y i.succ} :=
      Equiv.subtypeEquivRight (fun σ => by rw [Fin.forall_fin_succ]; tauto)
    have e2 := (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun σ : Perm T => IsPairing σ ∧ σ (x 0) = y 0)
      (fun σ => ∀ i : Fin j, σ (x i.succ) = y i.succ)).symm
    have e3 : {σ : {σ : Perm T // IsPairing σ ∧ σ (x 0) = y 0} //
          ∀ i : Fin j, σ.1 (x i.succ) = y i.succ} ≃
        {τ : {τ : Perm {z : T // z ≠ x 0 ∧ z ≠ y 0} // IsPairing τ} //
          ∀ i : Fin j, ((τ.1 (x' i)) : T) = y i.succ} :=
      Equiv.subtypeEquiv (exp_fixEquiv hxy) (fun σ => Iff.rfl)
    have e4 := Equiv.subtypeSubtypeEquivSubtypeInter
      (fun τ : Perm {z : T // z ≠ x 0 ∧ z ≠ y 0} => IsPairing τ)
      (fun τ => ∀ i : Fin j, ((τ (x' i)) : T) = y i.succ)
    have e5 : {τ : Perm {z : T // z ≠ x 0 ∧ z ≠ y 0} //
          IsPairing τ ∧ ∀ i : Fin j, ((τ (x' i)) : T) = y i.succ} ≃
        {τ : Perm {z : T // z ≠ x 0 ∧ z ≠ y 0} // IsPairing τ ∧ ∀ i, τ (x' i) = y' i} :=
      Equiv.subtypeEquivRight (fun τ => and_congr Iff.rfl
        (forall_congr' fun i => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))
    rw [Nat.card_congr (e1.trans (e2.trans (e3.trans (e4.trans e5)))), IH]
    congr 1
    omega

/-- The injections of `Fin j` into `s` number `(#s)_j`. -/
private theorem exp_card_inj {T : Type*} [Fintype T] [DecidableEq T] (j : ℕ) (s : Finset T) :
    #{f : Fin j → T | Function.Injective f ∧ ∀ i, f i ∈ s} = (#s).descFactorial j := by
  rw [← Fintype.card_subtype]
  let e : {f : Fin j → T // Function.Injective f ∧ ∀ i, f i ∈ s} ≃ (Fin j ↪ s) :=
    { toFun := fun f => ⟨fun i => ⟨f.1 i, f.2.2 i⟩, fun i i' h => f.2.1 (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨fun i => (g i).1, fun i i' h => g.injective (Subtype.ext h),
        fun i => (g i).2⟩
      left_inv := fun f => rfl
      right_inv := fun g => by ext i; rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

open Equiv in
/-- The pairings that send a given injection `f` of `Fin j` into `A` into `B`. -/
private theorem exp_card_into {T : Type} [Fintype T] [DecidableEq T] (hT : Even (Fintype.card T))
    (A B : Finset T) (hAB : Disjoint A B) (j : ℕ) (f : Fin j → T) (hf : Function.Injective f)
    (hfA : ∀ i, f i ∈ A) [DecidablePred (IsPairing (S := T))] :
    #{σ : Perm T | IsPairing σ ∧ ∀ i, σ (f i) ∈ B} =
      (#B).descFactorial j * (Fintype.card T - 2 * j - 1).doubleFactorial := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun σ : Perm T => fun i => σ (f i))
    (t := univ.filter fun g : Fin j → T => Function.Injective g ∧ ∀ i, g i ∈ B)]
  · rw [← exp_card_inj j B, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    simp only [mem_filter, mem_univ, true_and] at hg
    have hfg : Function.Injective (Sum.elim f g) :=
      hf.sumElim hg.1 (fun a b h => disjoint_left.1 hAB (hfA a) (h ▸ hg.2 b))
    rw [← exp_card_fix j f g hfg hT, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun i => h2 i ▸ hg.2 i⟩, h2⟩
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    exact ⟨σ.injective.comp hf, hσ.2⟩

/-- Summing over the pairings by the value of a count. -/
private theorem exp_sum_fiber {T : Type} [Fintype T] [DecidableEq T]
    [DecidablePred (IsPairing (S := T))] (a : ℕ) (c : Equiv.Perm T → ℕ) (hc : ∀ σ, c σ ≤ a)
    (h : ℕ → ℕ) :
    ∑ m ∈ range (a + 1), h m * Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ c σ = m} =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm T => IsPairing σ), h (c σ) := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun σ : Equiv.Perm T => IsPairing σ))
    (t := range (a + 1)) (g := c) (fun σ _ => mem_range.2 (Nat.lt_succ_of_le (hc σ)))]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter,
    sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 hσ).2.2]), sum_const, smul_eq_mul, mul_comm]

/-- The factorial moments of the number of pairs between two disjoint sets in a uniformly random
pairing: `∑_σ (M_σ)_j = (#A)_j (#B)_j (N - 2j - 1)!!`. -/
private theorem exp_moment {T : Type} [Fintype T] [DecidableEq T] (hT : Even (Fintype.card T))
    (A B : Finset T) (hAB : Disjoint A B) (a : ℕ) (ha : #A ≤ a) (c : Equiv.Perm T → ℕ)
    (hc : ∀ σ, c σ = #{x ∈ A | σ x ∈ B}) (j : ℕ) :
    ∑ m ∈ range (a + 1),
        m.descFactorial j * Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ c σ = m} =
      (#A).descFactorial j * (#B).descFactorial j *
        (Fintype.card T - 2 * j - 1).doubleFactorial := by
  classical
  rw [exp_sum_fiber a c (fun σ => (hc σ).trans_le ((card_filter_le _ _).trans ha))]
  have key : ∀ σ : Equiv.Perm T, (c σ).descFactorial j =
      ∑ f ∈ univ.filter (fun f : Fin j → T => Function.Injective f ∧ ∀ i, f i ∈ A),
        if ∀ i, σ (f i) ∈ B then 1 else 0 := by
    intro σ
    rw [hc, ← exp_card_inj j, ← card_filter, filter_filter]
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, forall_and, and_assoc]
  simp_rw [key]
  rw [sum_comm]
  rw [sum_congr rfl (g := fun _ => (#B).descFactorial j *
      (Fintype.card T - 2 * j - 1).doubleFactorial) (fun f hf => by
    simp only [mem_filter, mem_univ, true_and] at hf
    rw [← card_filter, filter_filter]
    exact exp_card_into hT A B hAB j f hf.1 hf.2)]
  rw [sum_const, smul_eq_mul, exp_card_inj, mul_assoc]

/-- The first `a ≤ N` elements of `Fin N`. -/
private theorem exp_card_lt (N a : ℕ) (h : a ≤ N) : #{x : Fin N | x.val < a} = a := by
  rw [Fin.card_filter_val_lt]; omega

/-- The `b` elements of `Fin N` after the first `a`, for `a + b ≤ N`. -/
private theorem exp_card_between (N a b : ℕ) (h : a + b ≤ N) :
    #{x : Fin N | a ≤ x.val ∧ x.val < a + b} = b := by
  have : (univ.filter fun x : Fin N => a ≤ x.val ∧ x.val < a + b) =
      (univ.filter fun x : Fin N => x.val < a + b) \ (univ.filter fun x : Fin N => x.val < a) := by
    ext x; simp only [Finset.mem_sdiff, mem_filter, mem_univ, true_and]; omega
  rw [this, card_sdiff_of_subset (fun x => by simp only [mem_filter, mem_univ, true_and]; omega),
    exp_card_lt N (a + b) h, exp_card_lt N a (by omega)]
  omega

/-- At most `a` of the first `a` half-edges are paired into the next `b`. -/
private theorem exp_count_le (n a b : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    #{x : Fin (2 * n) | x.val < a ∧ a ≤ (σ x).val ∧ (σ x).val < a + b} ≤ a :=
  (card_le_card (fun x => by
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => h.1)).trans (le_of_eq_of_le Fin.card_filter_val_lt (min_le_right _ _))

/-- The law `withinPairProb` sums to one. -/
private theorem exp_within_total (n a b : ℕ) :
    ∑ m ∈ range (a + 1), withinPairProb n a b m = 1 := by
  classical
  unfold withinPairProb
  rw [← sum_div]
  have hc := exp_count_le n a b
  have := exp_sum_fiber a _ hc (fun _ => 1)
  simp only [one_mul] at this
  have h2 : ∑ m ∈ range (a + 1), (Nat.card {σ : Equiv.Perm (Fin (2 * n)) // IsPairing σ ∧
      #{x : Fin (2 * n) | x.val < a ∧ a ≤ (σ x).val ∧ (σ x).val < a + b} = m} : ℝ) =
      (2 * n - 1).doubleFactorial := by
    rw [← Nat.cast_sum, this, sum_const, smul_eq_mul, mul_one]
    have h38 := equation38_diag (T := Fin (2 * n)) (by simp)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h38
    simp only [Fintype.card_fin] at h38
    exact_mod_cast h38
  rw [h2, div_self]
  exact_mod_cast (Nat.doubleFactorial_pos _).ne'

/-- The factorial moments of `withinPairProb`. -/
private theorem exp_within_moment (n a b j : ℕ) (hab : a + b ≤ 2 * n) :
    ∑ m ∈ range (a + 1), (m.descFactorial j : ℝ) * withinPairProb n a b m =
      (a.descFactorial j * b.descFactorial j * (2 * n - 2 * j - 1).doubleFactorial : ℝ) /
        (2 * n - 1).doubleFactorial := by
  classical
  unfold withinPairProb
  simp_rw [mul_div_assoc', ← sum_div]
  congr 1
  have := exp_moment (T := Fin (2 * n)) (by simp) (univ.filter fun x : Fin (2 * n) => x.val < a)
    (univ.filter fun x : Fin (2 * n) => a ≤ x.val ∧ x.val < a + b)
    (disjoint_filter.2 fun x _ h1 h2 => by omega) a
    (exp_card_lt _ _ (by omega)).le
    (fun σ => #{x : Fin (2 * n) | x.val < a ∧ a ≤ (σ x).val ∧ (σ x).val < a + b}) (fun σ => by
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and]) j
  rw [exp_card_lt _ _ (by omega), exp_card_between _ _ _ hab, Fintype.card_fin] at this
  exact_mod_cast this

/-- Bonferroni bounds for a law on `{0, …, a}`: `|E[(M)₂] - 2 P(2)| ≤ E[(M)₃]` and
`P(m) ≤ E[(M)₃]` for `m ≥ 3`. -/
private theorem exp_bonferroni (P : ℕ → ℝ) (a : ℕ) (hP : ∀ m, 0 ≤ P m)
    (hz : ∀ m, a < m → P m = 0) :
    |∑ m ∈ range (a + 1), (m.descFactorial 2 : ℝ) * P m - 2 * P 2| ≤
        ∑ m ∈ range (a + 1), (m.descFactorial 3 : ℝ) * P m ∧
      ∀ m, 3 ≤ m → P m ≤ ∑ m ∈ range (a + 1), (m.descFactorial 3 : ℝ) * P m := by
  have hE3 : 0 ≤ ∑ m ∈ range (a + 1), (m.descFactorial 3 : ℝ) * P m :=
    sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hP m)
  constructor
  · have h2 : ∑ m ∈ range (a + 1), (m.descFactorial 2 : ℝ) * P m - 2 * P 2 =
        ∑ m ∈ range (a + 1), ((m.descFactorial 2 : ℝ) * P m - if m = 2 then 2 * P 2 else 0) := by
      rw [sum_sub_distrib, sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [hz 2 (by simp at h; omega)]; ring
    have key : ∀ m, 0 ≤ (m.descFactorial 2 : ℝ) * P m - (if m = 2 then 2 * P 2 else 0) ∧
        (m.descFactorial 2 : ℝ) * P m - (if m = 2 then 2 * P 2 else 0) ≤
          (m.descFactorial 3 : ℝ) * P m := by
      intro m
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h | h
      · subst h; simp
      · subst h; simp
      · subst h; simp [Nat.descFactorial]
      · have hm2 : m ≠ 2 := by omega
        rw [ite_eq_right hm2, sub_zero]
        have hle : (m.descFactorial 2 : ℝ) ≤ m.descFactorial 3 := by
          exact_mod_cast (show m.descFactorial 2 ≤ m.descFactorial 3 by
            rw [Nat.descFactorial_succ m 2]; exact Nat.le_mul_of_pos_left _ (by omega))
        exact ⟨mul_nonneg (Nat.cast_nonneg _) (hP m), mul_le_mul_of_nonneg_right hle (hP m)⟩
    rw [h2, abs_of_nonneg (sum_nonneg fun m _ => (key m).1)]
    exact sum_le_sum fun m _ => (key m).2
  · intro m hm
    by_cases ha : m ≤ a
    · calc P m ≤ (m.descFactorial 3 : ℝ) * P m := by
            have : (1 : ℝ) ≤ m.descFactorial 3 := by
              exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by
                rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega)
            nlinarith [hP m]
        _ ≤ _ := single_le_sum (f := fun m => (m.descFactorial 3 : ℝ) * P m)
            (fun m _ => mul_nonneg (Nat.cast_nonneg _) (hP m)) (mem_range.2 (by omega))
    · rw [hz m (by omega)]; exact hE3

/-- `withinPairProb` is nonnegative. -/
private theorem exp_within_nonneg (n a b m : ℕ) : 0 ≤ withinPairProb n a b m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `withinPairProb` vanishes beyond `a`. -/
private theorem exp_within_zero (n a b m : ℕ) (h : a < m) : withinPairProb n a b m = 0 := by
  unfold withinPairProb
  rw [Nat.card_eq_zero.2 (Or.inl ⟨fun σ => ?_⟩), Nat.cast_zero, zero_div]
  have h1 := σ.2.2
  have h2 := exp_count_le n a b σ.1
  omega

/-- `E[(M)₂] = 4 C(a, 2) C(b, 2)/((2n - 3)(2n - 1))` inside a block of `2n` half-edges. -/
private theorem exp_within_E2 (a b : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∑ m ∈ range (a + 1), (m.descFactorial 2 : ℝ) * withinPairProb n a b m =
      4 * (a.choose 2 * b.choose 2 : ℝ) * (1 / ((2 * (n : ℝ) + -3) * (2 * n + -1))) := by
  filter_upwards [eventually_ge_atTop (a + b + 3)] with n hn
  rw [exp_within_moment n a b 2 (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
  rw [show 2 * (t + 3) - 2 * 2 - 1 = 2 * t + 1 by omega,
    show 2 * (t + 3) - 1 = (2 * t + 1) + 2 * 2 by omega, exp_doubleFactorial_add,
    Nat.descFactorial_eq_factorial_mul_choose a 2, Nat.descFactorial_eq_factorial_mul_choose b 2]
  simp only [prod_range_succ, prod_range_zero, one_mul]
  push_cast
  have h1 : ((2 * t + 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (2 * (t : ℝ) + 1 + 2 + 2 * 0) ≠ 0 := by positivity
  have h3 : (2 * (t : ℝ) + 1 + 2 + 2 * 1) ≠ 0 := by positivity
  have h4 : 2 * ((t : ℝ) + 3) + -3 ≠ 0 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h5 : 2 * ((t : ℝ) + 3) + -1 ≠ 0 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  field_simp
  ring

/-- `E[(M)₃] = (a)₃ (b)₃/((2n - 5)(2n - 3)(2n - 1))` inside a block of `2n` half-edges. -/
private theorem exp_within_E3 (a b : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∑ m ∈ range (a + 1), (m.descFactorial 3 : ℝ) * withinPairProb n a b m =
      (a.descFactorial 3 * b.descFactorial 3 : ℝ) *
        (1 / (2 * (n : ℝ) + -5) * (1 / (2 * (n : ℝ) + -3) * (1 / (2 * (n : ℝ) + -1)))) := by
  filter_upwards [eventually_ge_atTop (a + b + 4)] with n hn
  rw [exp_within_moment n a b 3 (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  rw [show 2 * (t + 4) - 2 * 3 - 1 = 2 * t + 1 by omega,
    show 2 * (t + 4) - 1 = (2 * t + 1) + 2 * 3 by omega, exp_doubleFactorial_add]
  simp only [prod_range_succ, prod_range_zero, one_mul]
  push_cast
  have h1 : ((2 * t + 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h2 : (2 * (t : ℝ) + 1 + 2 + 2 * 0) ≠ 0 := by positivity
  have h3 : (2 * (t : ℝ) + 1 + 2 + 2 * 1) ≠ 0 := by positivity
  have h3' : (2 * (t : ℝ) + 1 + 2 + 2 * 2) ≠ 0 := by positivity
  have h4 : 2 * ((t : ℝ) + 4) + -5 ≠ 0 := by linarith
  have h5 : 2 * ((t : ℝ) + 4) + -3 ≠ 0 := by linarith
  have h6 : 2 * ((t : ℝ) + 4) + -1 ≠ 0 := by linarith
  field_simp
  ring

/-- `E[(M)₃] = O(1/n³)` inside a block of `2n` half-edges. -/
private theorem exp_within_E3_isBigO (a b : ℕ) :
    (fun n => ∑ m ∈ range (a + 1), (m.descFactorial 3 : ℝ) * withinPairProb n a b m) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have h1 := (exp_inv_lin 2 (-3) two_pos).mul (exp_inv_lin 2 (-1) two_pos)
  rw [exp_one_div_mul] at h1
  have h := (exp_inv_lin 2 (-5) two_pos).mul h1
  rw [exp_one_div_mul] at h
  replace h := h.const_mul_left (a.descFactorial 3 * b.descFactorial 3 : ℝ)
  exact h.congr' (exp_within_E3 a b |>.mono fun n hn => hn.symm) EventuallyEq.rfl

/-- `P(2) = 2 C(a, 2) C(b, 2)/(2n)² + O(1/n³)` for the number of pairs between `a` and `b`
half-edges of a block of `2n`: `2 P(2)` is `E[(M)₂]` up to `E[(M)₃]`. -/
private theorem exp_within_two (a b : ℕ) :
    (fun n => withinPairProb n a b 2 - 2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2)
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have hE3 := exp_within_E3_isBigO a b
  have hB : (fun n => withinPairProb n a b 2 -
      (1 / 2) * ∑ m ∈ range (a + 1), (m.descFactorial 2 : ℝ) * withinPairProb n a b m) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
    refine (IsBigO.of_bound (1 / 2) (Eventually.of_forall fun n => ?_)).trans hE3
    have := (exp_bonferroni (withinPairProb n a b) a (exp_within_nonneg n a b)
      (exp_within_zero n a b)).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun m _ =>
      mul_nonneg (Nat.cast_nonneg _) (exp_within_nonneg n a b m))]
    have e : withinPairProb n a b 2 - 1 / 2 * ∑ m ∈ range (a + 1),
        (m.descFactorial 2 : ℝ) * withinPairProb n a b m =
        -(1 / 2) * (∑ m ∈ range (a + 1), (m.descFactorial 2 : ℝ) * withinPairProb n a b m -
          2 * withinPairProb n a b 2) := by ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hQ := (exp_inv_mul_sub 2 (-3) (-1) two_pos).const_mul_left
    (2 * (a.choose 2 * b.choose 2 : ℝ))
  refine (hB.add hQ).congr' ?_ EventuallyEq.rfl
  filter_upwards [exp_within_E2 a b] with n hn
  rw [hn]
  ring

/-- `P(m) = O(1/n³)` for `m ≥ 3`, since `P(m) ≤ E[(M)₃]`. -/
private theorem exp_within_small (a b m : ℕ) (hm : 3 ≤ m) :
    (fun n => withinPairProb n a b m) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)).trans (exp_within_E3_isBigO a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (exp_within_nonneg n a b m),
    abs_of_nonneg (sum_nonneg fun m _ =>
      mul_nonneg (Nat.cast_nonneg _) (exp_within_nonneg n a b m))]
  exact (exp_bonferroni (withinPairProb n a b) a (exp_within_nonneg n a b)
    (exp_within_zero n a b)).2 m hm

/-- Eq. (48) inside a block (`eq:lnp01_diag`): for fixed `a`, `b`, `ln [P(0) + P(1)] =
-(2/e_rr²) C(a, 2) C(b, 2) + O(1/e_rr³)` as the number `e_rr = 2n` of half-edges grows.

Departure from the paper: for two vertices of the same block the paper applies the hypergeometric
law (36) (`Ξ_rr ≈ ∏_{i>j} [P^rr_ij(0) + P^rr_ij(1)]`), the law of a bijection between two sets of
half-edges; inside a block the half-edges are paired among themselves, and the number of pairs
between the two vertices has the law of a pairing (`withinPairProb`). Its expansion has the same
leading term; it is computed from the factorial moments of that law and the Bonferroni
inequalities. -/
theorem equation48_diag (a b : ℕ) :
    (fun n : ℕ => log (withinPairProb n a b 0 + withinPairProb n a b 1) +
        2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have hv : (fun n : ℕ => 2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    ((isBigO_refl (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop).const_mul_left
      ((a.choose 2 * b.choose 2 : ℝ) / 2)).congr_left (fun n => by ring)
  exact (exp_assembly (fun n m => withinPairProb n a b m) a _
    (Eventually.of_forall fun n => exp_within_total n a b)
    (fun n m hm => exp_within_zero n a b m hm) (exp_within_two a b)
    (fun m hm => exp_within_small a b m hm) hv).1

/-! ### Self-loops -/

/-- `0 + 1 + ⋯ + (k - 1) = k (k - 1)/2`. -/
private theorem exp_sum_range_cast (k : ℕ) : ∑ j ∈ range k, (j : ℝ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `P_nl = 1 - C(k, 2)/e_rr + O(1/e_rr²)` with `e_rr = 2m`, from the product (46). -/
private theorem exp_noLoop_expand (k : ℕ) :
    (fun m : ℕ => noLoopProb (2 * m) k - 1 + (k.choose 2 : ℝ) / (2 * m)) =O[atTop]
      (fun m : ℕ => 1 / (m : ℝ) ^ 2) := by
  have h := exp_prod_expand (range k)
    (fun j (m : ℕ) => (2 * (m : ℝ) + (-(k : ℝ) - j)) / (2 * m + (-2 * (j : ℝ) - 1)))
    (fun j (m : ℕ) => ((-(k : ℝ) - j) - (-2 * (j : ℝ) - 1)) / (2 * m))
    (fun j _ => exp_factor 2 _ _ two_pos) (fun j _ => exp_inv_lin' 2 _ two_pos)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (k + 1)] with m hm
  rw [equation46 (by omega)]
  have hsum : ∑ j ∈ range k, ((-(k : ℝ) - j) - (-2 * (j : ℝ) - 1)) / (2 * m) =
      -(k.choose 2 : ℝ) / (2 * m) := by
    rw [← sum_div, Nat.cast_choose_two]
    congr 1
    rw [sum_congr rfl (fun j _ => by ring : ∀ j ∈ range k,
      ((-(k : ℝ) - j) - (-2 * (j : ℝ) - 1)) = (j : ℝ) + (1 - k)), sum_add_distrib,
      exp_sum_range_cast, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hsum, prod_congr rfl (fun j hj => by
    have := mem_range.1 hj
    have e1 : ((2 * m - k - j : ℕ) : ℝ) = 2 * m - k - j := by
      have h1 : (2 * m - k - j) + (k + j) = 2 * m := by omega
      have h2 := congrArg (Nat.cast (R := ℝ)) h1
      push_cast at h2
      linarith
    have e2 : ((2 * m - 2 * j - 1 : ℕ) : ℝ) = 2 * m - 2 * j - 1 := by
      have h1 : (2 * m - 2 * j - 1) + (2 * j + 1) = 2 * m := by omega
      have h2 := congrArg (Nat.cast (R := ℝ)) h1
      push_cast at h2
      linarith
    rw [e1, e2]
    ring_nf :
    ∀ j ∈ range k, (((2 * m - k - j : ℕ) : ℝ) / ((2 * m - 2 * j - 1 : ℕ) : ℝ)) =
      (2 * (m : ℝ) + (-(k : ℝ) - j)) / (2 * m + (-2 * (j : ℝ) - 1)))]
  ring

/-- **Eq. (49)** (`eq:lnpnl`): for a fixed number `k` of half-edges,
`ln P_nl = -(1/e_rr) C(k, 2) + O(1/e_rr²)` as the number `e_rr = 2m` of half-edges grows. The
paper prints `1/e_rs` for `1/e_rr`.

Departure from the paper: the expansion is computed on the exact product of factors, not through
Stirling's approximation as printed (see the module docstring). -/
theorem equation49 (k : ℕ) :
    (fun m : ℕ => log (noLoopProb (2 * m) k) + (k.choose 2 : ℝ) / (2 * m)) =O[atTop]
      (fun m : ℕ => 1 / (m : ℝ) ^ 2) := by
  have h := exp_noLoop_expand k
  have hc : (fun m : ℕ => (k.choose 2 : ℝ) / (2 * m)) =O[atTop] (fun m : ℕ => 1 / (m : ℝ) ^ 1) :=
    exp_inv_lin' 2 _ two_pos
  have := exp_log_expand (f := fun m => noLoopProb (2 * m) k)
    (g := fun m => -((k.choose 2 : ℝ) / (2 * m))) (exp_tendsto_pow 1 one_pos)
    (((h.trans (exp_pow_mono (by norm_num))).sub hc).congr_left (fun m => by ring))
    (h.congr_left (fun m => by ring))
    ((isBigO_refl (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop).congr_left (fun m => by ring))
  exact this.congr_left (fun m => by ring)

/-- **Eq. (52)**: `ln P_nl = -k⁺ k⁻ / e_rr + O(1/e_rr²)` for fixed `k⁺`, `k⁻`. -/
theorem equation52 (kout kin : ℕ) :
    (fun e : ℕ => log (hypergeomProb e kout kin 0) + (kout * kin : ℝ) / e) =O[atTop]
      (fun e : ℕ => 1 / (e : ℝ) ^ 2) := by
  have h := exp_prod_expand (range kin)
    (fun j (e : ℕ) => (1 * (e : ℝ) + (-(kout : ℝ) - j)) / (1 * e + (-(j : ℝ))))
    (fun j (e : ℕ) => ((-(kout : ℝ) - j) - (-(j : ℝ))) / (1 * e))
    (fun j _ => exp_factor 1 _ _ one_pos) (fun j _ => exp_inv_lin' 1 _ one_pos)
  have h' : (fun e : ℕ => hypergeomProb e kout kin 0 - 1 + (kout * kin : ℝ) / e) =O[atTop]
      (fun e : ℕ => 1 / (e : ℝ) ^ 2) := by
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (kout + kin + 1)] with e he
    rw [hypergeomProb_zero_eq (by omega), exp_choose_ratio e kout kin (by omega),
      sum_congr rfl (fun j _ => by ring : ∀ j ∈ range kin,
        ((-(kout : ℝ) - j) - (-(j : ℝ))) / (1 * e) = -(kout : ℝ) / e),
      sum_const, card_range, nsmul_eq_mul,
      prod_congr rfl (fun j _ => by ring_nf : ∀ j ∈ range kin,
        (1 * (e : ℝ) + (-(kout : ℝ) - j)) / (1 * e + (-(j : ℝ))) = ((e : ℝ) - kout - j) / (e - j))]
    ring
  have hc : (fun e : ℕ => (kout * kin : ℝ) / e) =O[atTop] (fun e : ℕ => 1 / (e : ℝ) ^ 1) :=
    (exp_inv_lin' 1 (kout * kin : ℝ) one_pos).congr_left (fun e => by ring)
  have := exp_log_expand (f := fun e => hypergeomProb e kout kin 0)
    (g := fun e => -((kout * kin : ℝ) / e)) (exp_tendsto_pow 1 one_pos)
    (((h'.trans (exp_pow_mono (by norm_num))).sub hc).congr_left (fun e => by ring))
    (h'.congr_left (fun e => by ring))
    ((isBigO_refl (fun e : ℕ => 1 / (e : ℝ) ^ 2) atTop).congr_left (fun e => by ring))
  exact this.congr_left (fun e => by ring)

/-- `(M + j)! = M! (M + 1) ⋯ (M + j)`. -/
private theorem exp_factorial_add (M j : ℕ) :
    (M + j).factorial = M.factorial * ∏ i ∈ range j, (M + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, Nat.factorial_succ, ih, prod_range_succ]; ring

/-- `0!! = 1`. -/
private theorem exp_doubleFactorial_zero : Nat.doubleFactorial 0 = 1 := rfl

/-- `P̂(m)` for `e_rr = 2n > 2k` as a product: `C(k, 2m) (2m - 1)!!` times `k - 2m` factors
`1 + O(1/n)` and `m` factors `O(1/n)`. -/
private theorem exp_loop_eq {k m n : ℕ} (hm : 2 * m ≤ k) (hn : k + 1 ≤ n) :
    loopProb (2 * n) k m = (k.choose (2 * m) * (2 * m - 1).doubleFactorial : ℝ) *
      (∏ i ∈ range (k - 2 * m), ((2 * (n : ℝ) + ((2 * m : ℝ) - 2 * k + 1 + i)) /
        (2 * (n : ℝ) + ((2 * m : ℝ) - 2 * k + 1 + 2 * i)))) *
      ∏ i ∈ range m,
        (1 / (2 * (n : ℝ) + ((2 * m : ℝ) - 2 * k + 1 + 2 * ((k - 2 * m : ℕ) + i)))) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 2 * m := ⟨k - 2 * m, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + p + 2 * m + 1 := ⟨n - (p + 2 * m + 1), by omega⟩
  unfold loopProb
  rw [ite_eq_left hm]
  have e1 : 2 * (t + p + 2 * m + 1) - (p + 2 * m) = (2 * t + 2 * m + 2) + p := by omega
  have e2 : 2 * (t + p + 2 * m + 1) - 2 * (p + 2 * m) + 2 * m = 2 * t + 2 * m + 2 := by omega
  have e3 : 2 * (t + p + 2 * m + 1) - 2 * (p + 2 * m) + 2 * m - 1 = 2 * t + 2 * m + 1 := by
    omega
  have e4 : 2 * (t + p + 2 * m + 1) - 1 = (2 * t + 2 * m + 1) + 2 * (p + m) := by omega
  have e5 : p + 2 * m - 2 * m = p := by omega
  rw [e1, e3, e2, e4, e5, exp_factorial_add, exp_doubleFactorial_add, prod_range_add,
    prod_div_distrib, prod_div_distrib, prod_const_one]
  have hA : ((∏ i ∈ range p, (2 * t + 2 * m + 2 + 1 + i) : ℕ) : ℝ) = ∏ x ∈ range p,
      (2 * ((t + p + 2 * m + 1 : ℕ) : ℝ) + (2 * (m : ℝ) - 2 * ((p + 2 * m : ℕ) : ℝ) + 1 + x)) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun i _ => by push_cast; ring
  have hB : ((∏ x ∈ range p, (2 * t + 2 * m + 1 + 2 + 2 * x) : ℕ) : ℝ) = ∏ x ∈ range p,
      (2 * ((t + p + 2 * m + 1 : ℕ) : ℝ) +
        (2 * (m : ℝ) - 2 * ((p + 2 * m : ℕ) : ℝ) + 1 + 2 * x)) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun i _ => by push_cast; ring
  have hC : ((∏ x ∈ range m, (2 * t + 2 * m + 1 + 2 + 2 * (p + x)) : ℕ) : ℝ) = ∏ x ∈ range m,
      (2 * ((t + p + 2 * m + 1 : ℕ) : ℝ) + (2 * (m : ℝ) - 2 * ((p + 2 * m : ℕ) : ℝ) + 1 +
        2 * ((p : ℝ) + x))) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun i _ => by push_cast; ring
  have hB0 : ((∏ x ∈ range p, (2 * t + 2 * m + 1 + 2 + 2 * x) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (prod_pos fun i _ => by omega).ne'
  have hC0 : ((∏ x ∈ range m, (2 * t + 2 * m + 1 + 2 + 2 * (p + x)) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (prod_pos fun i _ => by omega).ne'
  rw [hB] at hB0
  rw [hC] at hC0
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hA, hB, hC]
  generalize (∏ x ∈ range p,
      (2 * ((t + p + 2 * m + 1 : ℕ) : ℝ) + (2 * (m : ℝ) - 2 * ((p + 2 * m : ℕ) : ℝ) + 1 + x))) = A
    at *
  generalize (∏ x ∈ range p,
      (2 * ((t + p + 2 * m + 1 : ℕ) : ℝ) +
        (2 * (m : ℝ) - 2 * ((p + 2 * m : ℕ) : ℝ) + 1 + 2 * x))) = B
    at *
  generalize (∏ x ∈ range m,
      (2 * ((t + p + 2 * m + 1 : ℕ) : ℝ) + (2 * (m : ℝ) - 2 * ((p + 2 * m : ℕ) : ℝ) + 1 +
        2 * ((p : ℝ) + x)))) = C at *
  have h1 : ((2 * t + 2 * m + 2).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * t + 2 * m + 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  field_simp

/-- The factors `1 + O(1/n)` of `P̂(m)` multiply to `1 + O(1/n)`. -/
private theorem exp_loop_F (k m : ℕ) :
    (fun n : ℕ => ∏ i ∈ range (k - 2 * m), ((2 * (n : ℝ) + ((2 * m : ℝ) - 2 * k + 1 + i)) /
        (2 * (n : ℝ) + ((2 * m : ℝ) - 2 * k + 1 + 2 * i))) - 1) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 1) :=
  exp_prod_one _ _ (fun _ _ => exp_factor_one 2 _ _ two_pos)

/-- `P̂(m) = 0` for `2m > k`. -/
private theorem exp_loop_zero (e k m : ℕ) (h : k < 2 * m) : loopProb e k m = 0 := by
  unfold loopProb
  exact ite_eq_right (by omega)

/-- The law of self-loops (`claim:phat`, Sec. V C): `P̂(0) = P_nl`, `P̂(1) = C(k, 2)/e_rr +
O(1/e_rr²)` and `P̂(m) = O(1/e_rr^m)`, for fixed `k`, as `e_rr = 2n` grows. -/
theorem phat (k : ℕ) :
    (∀ e, loopProb e k 0 = noLoopProb e k) ∧
      (fun n : ℕ => loopProb (2 * n) k 1 - (k.choose 2 : ℝ) / (2 * n)) =O[atTop]
        (fun n : ℕ => 1 / (n : ℝ) ^ 2) ∧
      ∀ m : ℕ, (fun n : ℕ => loopProb (2 * n) k m) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ m) := by
  refine ⟨fun e => ?_, ?_, fun m => ?_⟩
  · unfold loopProb noLoopProb
    rw [ite_eq_left (by omega)]
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, zero_tsub,
      exp_doubleFactorial_zero, one_mul, add_zero]
    ring
  · by_cases hk : 2 ≤ k
    · have hG := exp_inv_lin 2 ((2 * 1 : ℝ) - 2 * k + 1 + 2 * ((k - 2 * 1 : ℕ) + (0 : ℕ))) two_pos
      have hG' := exp_inv_lin_sub 2 ((2 * 1 : ℝ) - 2 * k + 1 + 2 * ((k - 2 * 1 : ℕ) + (0 : ℕ)))
        two_pos
      have t1 := (exp_loop_F k 1).mul hG
      rw [exp_one_div_mul] at t1
      have := (t1.add hG').const_mul_left (k.choose 2 : ℝ)
      refine this.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      rw [exp_loop_eq (by omega) hn, prod_range_one]
      simp only [mul_one, Nat.doubleFactorial, Nat.cast_one, show 2 * 1 - 1 = 1 by rfl]
      ring
    · have h0 : k.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      refine (isBigO_zero (E' := ℝ) _ _).congr_left (fun n => ?_)
      rw [exp_loop_zero _ k 1 (by omega), h0]
      simp
  · by_cases hm : 2 * m ≤ k
    · have hG : (fun n : ℕ => ∏ i ∈ range m,
          (1 / (2 * (n : ℝ) + ((2 * m : ℝ) - 2 * k + 1 + 2 * ((k - 2 * m : ℕ) + i))))) =O[atTop]
          (fun n : ℕ => 1 / (n : ℝ) ^ m) := by
        have := IsBigO.finsetProd (s := range m) (g := fun _ (n : ℕ) => 1 / (n : ℝ) ^ 1)
          (fun i _ => exp_inv_lin 2 ((2 * m : ℝ) - 2 * k + 1 + 2 * ((k - 2 * m : ℕ) + i)) two_pos)
        refine this.congr_right (fun n => ?_)
        rw [prod_const, card_range, pow_one, one_div_pow]
      have := ((exp_bounded_of_one (exp_loop_F k m)).const_mul_left
        ((k.choose (2 * m) * (2 * m - 1).doubleFactorial : ℝ))).mul hG
      simp only [one_mul] at this
      refine this.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      rw [exp_loop_eq hm hn]
    · refine (isBigO_zero (E' := ℝ) _ _).congr_left (fun n => ?_)
      rw [exp_loop_zero _ k m (by omega)]

/-- **Eq. (56)** (`eq:lnmfact`): `ln ⟨m!⟩ = (2/n²) C(a, 2) C(b, 2) + O(1/n³)`, with
`⟨m!⟩ = ∑_m m! P(m)` over the hypergeometric law (36).

Departure from the paper: the expansion is computed on the exact product of factors, not through
Stirling's approximation as printed (see the module docstring). -/
theorem equation56 (a b : ℕ) :
    (fun n : ℕ => log (∑ m ∈ range (a + 1), (m.factorial : ℝ) * hypergeomProb n a b m) -
        2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have hv : (fun n : ℕ => 2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    ((isBigO_refl (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop).const_mul_left
      (2 * (a.choose 2 * b.choose 2 : ℝ))).congr_left (fun n => by ring)
  exact (exp_assembly (fun n m => hypergeomProb n a b m) a _
    (eventually_ge_atTop (a + b) |>.mono fun n hn => exp_hyper_sum n a b hn)
    (fun n m hm => exp_hyper_zero n a b m hm) (exp_hyper_two a b)
    (fun m hm => (exp_hyper_small a b m).trans (exp_pow_mono hm)) hv).2

/-- Eq. (56) inside a block (`eq:lnmfact_diag`): `ln ⟨m!⟩ = (2/e_rr²) C(a, 2) C(b, 2) +
O(1/e_rr³)`.

Departure from the paper: for two vertices of the same block the paper applies the hypergeometric
law (36) (`Ξ_rr ≈ ∏_{i>j} [P^rr_ij(0) + P^rr_ij(1)]`), the law of a bijection between two sets of
half-edges; inside a block the half-edges are paired among themselves, and the number of pairs
between the two vertices has the law of a pairing (`withinPairProb`). Its expansion has the same
leading term; it is computed from the factorial moments of that law and the Bonferroni
inequalities. -/
theorem equation56_diag (a b : ℕ) :
    (fun n : ℕ => log (∑ m ∈ range (a + 1), (m.factorial : ℝ) * withinPairProb n a b m) -
        2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  have hv : (fun n : ℕ => 2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    ((isBigO_refl (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop).const_mul_left
      ((a.choose 2 * b.choose 2 : ℝ) / 2)).congr_left (fun n => by ring)
  exact (exp_assembly (fun n m => withinPairProb n a b m) a _
    (Eventually.of_forall fun n => exp_within_total n a b)
    (fun n m hm => exp_within_zero n a b m hm) (exp_within_two a b)
    (fun m hm => exp_within_small a b m hm) hv).2

/-- **Eq. (57)** (`eq:ln2mfact`): `ln ⟨(2m)!!⟩ = (1/e_rr) C(k, 2) + O(1/e_rr²)`, with
`⟨(2m)!!⟩ = ∑_m (2m)!! P̂(m)`.

Departure from the paper: the expansion is computed on the exact product of factors, not through
Stirling's approximation as printed (see the module docstring). -/
theorem equation57 (k : ℕ) :
    (fun n : ℕ => log (∑ m ∈ range (k + 1), ((2 * m).doubleFactorial : ℝ) * loopProb (2 * n) k m) -
        (k.choose 2 : ℝ) / (2 * n)) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  obtain ⟨h0, h1, hm⟩ := phat k
  have hR : (fun n : ℕ => ∑ x ∈ range k, ((2 * (x + 2)).doubleFactorial : ℝ) *
      loopProb (2 * n) k (x + 2)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    exp_sum _ (fun x _ => ((hm (x + 2)).trans (exp_pow_mono (by omega))).const_mul_left _)
  have hsum : (fun n : ℕ => ∑ m ∈ range (k + 1), ((2 * m).doubleFactorial : ℝ) *
      loopProb (2 * n) k m - 1 - (k.choose 2 : ℝ) / (2 * n)) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    refine (((exp_noLoop_expand k).add (h1.const_mul_left 2)).add hR).congr (fun n => ?_)
      (fun n => rfl)
    rw [exp_sum_split2 (fun m => ((2 * m).doubleFactorial : ℝ) * loopProb (2 * n) k m) k
      (fun m hm => by simp [exp_loop_zero _ k m (by omega)]), h0]
    simp only [mul_zero, mul_one, exp_doubleFactorial_zero, Nat.cast_one, one_mul]
    norm_num
    ring
  have hc : (fun n : ℕ => (k.choose 2 : ℝ) / (2 * n)) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 1) :=
    exp_inv_lin' 2 _ two_pos
  exact exp_log_expand (exp_tendsto_pow 1 one_pos)
    (((hsum.trans (exp_pow_mono (by norm_num))).add hc).congr_left (fun n => by ring)) hsum
    ((isBigO_refl (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop).congr_left (fun n => by ring))

end Peixoto2012
