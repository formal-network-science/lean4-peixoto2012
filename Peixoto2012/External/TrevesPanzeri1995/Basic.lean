module

public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Treves and Panzeri (1995): the upward bias of the plug-in mutual information

A. Treves and S. Panzeri, *The upward bias in measures of information derived from limited data
samples*, Neural Computation 7, 399-407 (1995).

The mutual information of the empirical distribution of `N` independent samples of a pair
`(x, y)` overestimates the mutual information of the distribution, by
`(X - 1)(Y - 1) / (2N) + O(1/N²)` nats, `X` and `Y` being the numbers of values of `x` and `y`.
The statement here is in nats, for a distribution that charges every pair of values, with the
samples drawn independently from it (the counts of the cells are then multinomial). -/

@[expose] public section

namespace External.TrevesPanzeri1995

open Finset Real Filter Asymptotics

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The mutual information `∑_xy p_xy ln (p_xy / (p_x p_y))` of a joint distribution, in nats. -/
noncomputable def mutualInformation (p : X × Y → ℝ) : ℝ :=
  ∑ z, p z * log (p z / ((∑ y, p (z.1, y)) * ∑ x, p (x, z.2)))

/-- The empirical distribution of a sample `ω` of `N` pairs. -/
noncomputable def empirical {N : ℕ} (ω : Fin N → X × Y) (z : X × Y) : ℝ :=
  (#{t | ω t = z} : ℝ) / N

/-- The mean of the plug-in mutual information over `N` independent samples from `p`. -/
noncomputable def expectedPluginMI (p : X × Y → ℝ) (N : ℕ) : ℝ :=
  ∑ ω : Fin N → X × Y, (∏ t, p (ω t)) * mutualInformation (empirical ω)

/-- `g(u) = (1 + u) ln (1 + u) - u - u²/2 + u³/6`, the remainder of the third-order expansion of
`(1 + u) ln (1 + u)` at `0`, is at most `4u⁴` in absolute value for `u ≥ -1`: for `|u| ≤ 1/2` by the
series of the logarithm, and for `|u| > 1/2` by `u ≤ (1 + u) ln (1 + u) ≤ u + u²`. -/
private lemma tp_g_bound (u : ℝ) (hu : -1 ≤ u) :
    |(1 + u) * log (1 + u) - u - u ^ 2 / 2 + u ^ 3 / 6| ≤ 4 * u ^ 4 := by
  rcases le_or_gt |u| (1 / 2) with h | h
  · have hlog := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at hlog
    have hu4 : |u| ^ 4 = u ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
    rw [hu4] at hlog
    have h4 : 0 ≤ u ^ 4 := by positivity
    have hE : |log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ 2 * u ^ 4 := by
      have h1 : u ^ 4 / (1 - |u|) ≤ 2 * u ^ 4 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have : log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) =
          (0 + (-u) ^ (0 + 1) / ((0 : ℕ) + 1) + (-u) ^ (1 + 1) / ((1 : ℕ) + 1) +
            (-u) ^ (2 + 1) / ((2 : ℕ) + 1) + log (1 + u)) := by push_cast; ring
      rw [this]; exact hlog.trans h1
    obtain ⟨h1, h2⟩ := abs_le.mp hE
    have hu' : -(1 / 2) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp h
    rw [abs_le]
    have key : (1 + u) * log (1 + u) - u - u ^ 2 / 2 + u ^ 3 / 6 =
        u ^ 4 / 3 + (1 + u) * (log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)) := by ring
    rw [key]
    constructor
    · nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + u by linarith)
        (show 0 ≤ log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) + 2 * u ^ 4 by linarith),
        mul_nonneg (show (0:ℝ) ≤ 3 / 2 - (1 + u) by linarith) h4]
    · nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + u by linarith)
        (show 0 ≤ 2 * u ^ 4 - (log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)) by linarith),
        mul_nonneg (show (0:ℝ) ≤ 3 / 2 - (1 + u) by linarith) h4]
  · have hu2 : 1 / 4 < u ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 < |u| ^ 2 := by gcongr
      rw [sq_abs] at this; linarith
    have hw : u ≤ (1 + u) * log (1 + u) ∧ (1 + u) * log (1 + u) ≤ u + u ^ 2 := by
      rcases (show (0:ℝ) ≤ 1 + u by linarith).eq_or_lt with h0 | h0
      · rw [← h0]; constructor <;> nlinarith
      · constructor
        · have := Real.one_sub_inv_le_log_of_pos h0
          have h' := mul_le_mul_of_nonneg_left this h0.le
          rw [mul_sub, mul_inv_cancel₀ h0.ne'] at h'
          linarith
        · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h0) h0.le
          nlinarith
    obtain ⟨hw1, hw2⟩ := hw
    have habs : |u| ≤ 2 * u ^ 2 := by
      have : |u| * (1 / 2) < |u| * |u| := mul_lt_mul_of_pos_left h (by linarith)
      rw [← sq, sq_abs] at this; linarith
    have hcube : |u ^ 3| ≤ 2 * u ^ 4 := by
      rw [abs_pow, show |u| ^ 3 = |u| * u ^ 2 by rw [pow_succ, sq_abs, mul_comm]]
      nlinarith [sq_nonneg u]
    obtain ⟨hc1, hc2⟩ := abs_le.mp hcube
    rw [abs_le]
    constructor <;> nlinarith

/-- The third-order expansion of `t ln t` at `q > 0`, with a remainder at most `4 (t - q)⁴ / q³`
for every `t ≥ 0`: with `t = q (1 + u)` the remainder is `q g(u)`. -/
private lemma tp_psi_taylor (q t : ℝ) (hq : 0 < q) (ht : 0 ≤ t) :
    |t * log t - (q * log q + (log q + 1) * (t - q) + (t - q) ^ 2 / (2 * q) -
      (t - q) ^ 3 / (6 * q ^ 2))| ≤ 4 * (t - q) ^ 4 / q ^ 3 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = q * (1 + u) := ⟨(t - q) / q, by field_simp; ring⟩
  have hu : -1 ≤ u := by
    by_contra h
    have : q * (1 + u) < 0 := mul_neg_of_pos_of_neg hq (by linarith)
    linarith
  have hlog : q * (1 + u) * log (q * (1 + u)) =
      q * (1 + u) * log q + q * ((1 + u) * log (1 + u)) := by
    rcases (show (0:ℝ) ≤ 1 + u by linarith).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [log_mul hq.ne' h0.ne']; ring
  have htq : q * (1 + u) - q = q * u := by ring
  rw [hlog, htq]
  have key : q * (1 + u) * log q + q * ((1 + u) * log (1 + u)) -
      (q * log q + (log q + 1) * (q * u) + (q * u) ^ 2 / (2 * q) - (q * u) ^ 3 / (6 * q ^ 2)) =
      q * ((1 + u) * log (1 + u) - u - u ^ 2 / 2 + u ^ 3 / 6) := by
    field_simp; ring
  rw [key, abs_mul, abs_of_pos hq]
  calc q * |(1 + u) * log (1 + u) - u - u ^ 2 / 2 + u ^ 3 / 6| ≤ q * (4 * u ^ 4) :=
        mul_le_mul_of_nonneg_left (tp_g_bound u hu) hq.le
    _ = 4 * (q * u) ^ 4 / q ^ 3 := by field_simp

section Expectation

variable {α : Type*} [Fintype α]

/-- The mean of `F` over `N` independent draws from `p`. -/
private noncomputable def tpE (p : α → ℝ) (N : ℕ) (F : (Fin N → α) → ℝ) : ℝ :=
  ∑ ω : Fin N → α, (∏ t, p (ω t)) * F ω

/-- The first draw and the `N` others are independent. -/
private lemma tpE_succ (p : α → ℝ) (N : ℕ) (F : (Fin (N + 1) → α) → ℝ) :
    tpE p (N + 1) F = ∑ a, p a * tpE p N (fun ω => F (Fin.cons a ω)) := by
  unfold tpE
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [Fin.prod_univ_succ, mul_assoc]

/-- The number of draws of `ω` that fall in `S`. -/
private noncomputable def cnt [DecidableEq α] {N : ℕ} (S : Finset α) (ω : Fin N → α) : ℝ :=
  ((#{t | ω t ∈ S} : ℕ) : ℝ)

omit [Fintype α] in
private lemma cnt_cons [DecidableEq α] {N : ℕ} (S : Finset α) (a : α) (ω : Fin N → α) :
    cnt S (Fin.cons a ω : Fin (N + 1) → α) = cnt S ω + if a ∈ S then 1 else 0 := by
  unfold cnt
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

omit [Fintype α] in
private lemma cnt_zero [DecidableEq α] (S : Finset α) (ω : Fin 0 → α) : cnt S ω = 0 := by
  simp [cnt]

private lemma tpE_zero (p : α → ℝ) (F : (Fin 0 → α) → ℝ) : tpE p 0 F = F Fin.elim0 := by
  simp [tpE, Subsingleton.elim _ (Fin.elim0 : Fin 0 → α)]

private lemma tpE_poly (p : α → ℝ) (N : ℕ) (G : (Fin N → α) → ℝ) (c0 c1 c2 c3 c4 : ℝ) :
    tpE p N (fun ω => c0 + c1 * G ω + c2 * G ω ^ 2 + c3 * G ω ^ 3 + c4 * G ω ^ 4) =
      c0 * tpE p N (fun _ => 1) + c1 * tpE p N G + c2 * tpE p N (fun ω => G ω ^ 2) +
        c3 * tpE p N (fun ω => G ω ^ 3) + c4 * tpE p N (fun ω => G ω ^ 4) := by
  unfold tpE
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- One more draw adds to the centred count `1 - q` with probability `q` and `-q` otherwise. -/
private lemma tpE_succ_dev [DecidableEq α] (p : α → ℝ) (hsum : ∑ a, p a = 1) (S : Finset α) (q : ℝ)
    (hq : ∑ a ∈ S, p a = q) (N : ℕ) (h : ℝ → ℝ) :
    tpE p (N + 1) (fun ω => h (cnt S ω - ((N + 1 : ℕ) : ℝ) * q)) =
      q * tpE p N (fun ω => h (cnt S ω - N * q + (1 - q))) +
        (1 - q) * tpE p N (fun ω => h (cnt S ω - N * q + -q)) := by
  rw [tpE_succ]
  have key : ∀ a, p a * tpE p N (fun ω => h (cnt S (Fin.cons a ω : Fin (N + 1) → α) -
      ((N + 1 : ℕ) : ℝ) * q)) = if a ∈ S then p a * tpE p N (fun ω => h (cnt S ω - N * q + (1 - q)))
        else p a * tpE p N (fun ω => h (cnt S ω - N * q + -q)) := by
    intro a
    split_ifs with ha
    · congr 1; congr 1; funext ω; rw [cnt_cons, ite_eq_left ha]; push_cast; ring_nf
    · congr 1; congr 1; funext ω; rw [cnt_cons, ite_eq_right ha]; push_cast; ring_nf
  simp_rw [key]
  rw [Finset.sum_ite, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 : ∑ a ∈ univ.filter (· ∈ S), p a = q := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hq]
  have h2 : ∑ a ∈ univ.filter (· ∉ S), p a = 1 - q := by
    rw [← hsum, ← h1, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]; ring
  rw [h1, h2]

private lemma tpE_shift (p : α → ℝ) (N : ℕ) (G : (Fin N → α) → ℝ) (c : ℝ) :
    tpE p N (fun ω => G ω + c) = c * tpE p N (fun _ => 1) + tpE p N G ∧
    tpE p N (fun ω => (G ω + c) ^ 2) = c ^ 2 * tpE p N (fun _ => 1) + 2 * c * tpE p N G +
      tpE p N (fun ω => G ω ^ 2) ∧
    tpE p N (fun ω => (G ω + c) ^ 3) = c ^ 3 * tpE p N (fun _ => 1) + 3 * c ^ 2 * tpE p N G +
      3 * c * tpE p N (fun ω => G ω ^ 2) + tpE p N (fun ω => G ω ^ 3) ∧
    tpE p N (fun ω => (G ω + c) ^ 4) = c ^ 4 * tpE p N (fun _ => 1) + 4 * c ^ 3 * tpE p N G +
      6 * c ^ 2 * tpE p N (fun ω => G ω ^ 2) + 4 * c * tpE p N (fun ω => G ω ^ 3) +
        tpE p N (fun ω => G ω ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun ω => G ω + c) = fun ω => c + 1 * G ω + 0 * G ω ^ 2 + 0 * G ω ^ 3 + 0 * G ω ^ 4
      from funext fun ω => by ring, tpE_poly]; ring
  · rw [show (fun ω => (G ω + c) ^ 2) = fun ω => c ^ 2 + 2 * c * G ω + 1 * G ω ^ 2 + 0 * G ω ^ 3 +
      0 * G ω ^ 4 from funext fun ω => by ring, tpE_poly]; ring
  · rw [show (fun ω => (G ω + c) ^ 3) = fun ω => c ^ 3 + 3 * c ^ 2 * G ω + 3 * c * G ω ^ 2 +
      1 * G ω ^ 3 + 0 * G ω ^ 4 from funext fun ω => by ring, tpE_poly]; ring
  · rw [show (fun ω => (G ω + c) ^ 4) = fun ω => c ^ 4 + 4 * c ^ 3 * G ω + 6 * c ^ 2 * G ω ^ 2 +
      4 * c * G ω ^ 3 + 1 * G ω ^ 4 from funext fun ω => by ring, tpE_poly]; ring

/-- The central moments of the number of draws in `S`, a binomial variable of `N` trials and
success probability `q`, up to the fourth. -/
private lemma tp_moments [DecidableEq α] (p : α → ℝ) (hsum : ∑ a, p a = 1) (S : Finset α) (q : ℝ)
    (hq : ∑ a ∈ S, p a = q) (N : ℕ) :
    tpE p N (fun _ => 1) = 1 ∧
    tpE p N (fun ω => cnt S ω - N * q) = 0 ∧
    tpE p N (fun ω => (cnt S ω - N * q) ^ 2) = N * (q * (1 - q)) ∧
    tpE p N (fun ω => (cnt S ω - N * q) ^ 3) = N * (q * (1 - q)) * (1 - 2 * q) ∧
    tpE p N (fun ω => (cnt S ω - N * q) ^ 4) =
      3 * N * (N - 1) * (q * (1 - q)) ^ 2 + N * (q * (1 - q)) * (1 - 3 * (q * (1 - q))) := by
  induction N with
  | zero => simp [tpE_zero, cnt_zero]
  | succ N ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    obtain ⟨a1, a2, a3, a4⟩ := tpE_shift p N (fun ω => cnt S ω - N * q) (1 - q)
    obtain ⟨b1, b2, b3, b4⟩ := tpE_shift p N (fun ω => cnt S ω - N * q) (-q)
    have e0 := tpE_succ_dev p hsum S q hq N (fun _ => 1)
    have e1 := tpE_succ_dev p hsum S q hq N (fun x => x)
    have e2 := tpE_succ_dev p hsum S q hq N (fun x => x ^ 2)
    have e3 := tpE_succ_dev p hsum S q hq N (fun x => x ^ 3)
    have e4 := tpE_succ_dev p hsum S q hq N (fun x => x ^ 4)
    rw [h0] at e0
    rw [e1, a1, b1, h0, h1]
    refine ⟨by rw [e0]; ring, by ring, ?_, ?_, ?_⟩
    · rw [e2, a2, b2, h0, h1, h2]; push_cast; ring
    · rw [e3, a3, b3, h0, h1, h2, h3]; push_cast; ring
    · rw [e4, a4, b4, h0, h1, h2, h3, h4]; push_cast; ring

private lemma tpE_add (p : α → ℝ) (N : ℕ) (F G : (Fin N → α) → ℝ) :
    tpE p N (fun ω => F ω + G ω) = tpE p N F + tpE p N G := by
  unfold tpE; rw [← Finset.sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring

private lemma tpE_const_mul (p : α → ℝ) (N : ℕ) (c : ℝ) (F : (Fin N → α) → ℝ) :
    tpE p N (fun ω => c * F ω) = c * tpE p N F := by
  unfold tpE; rw [Finset.mul_sum]; exact sum_congr rfl fun ω _ => by ring

private lemma tpE_abs_le (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (N : ℕ) (F G : (Fin N → α) → ℝ)
    (h : ∀ ω, |F ω| ≤ G ω) : |tpE p N F| ≤ tpE p N G := by
  unfold tpE
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun t _ => hp _)]
  exact mul_le_mul_of_nonneg_left (h ω) (Finset.prod_nonneg fun t _ => hp _)

/-- The expansion of the plug-in entropy of one cell (Miller 1955, Harris 1975): if each draw
falls in `S` with probability `q > 0`, the mean of `P̂ ln P̂`, `P̂` the proportion of the `N` draws
in `S`, is `q ln q + (1 - q) / (2N) + O(1/N²)`. -/
private lemma tp_entropy_term [DecidableEq α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (S : Finset α) (q : ℝ) (hq : ∑ a ∈ S, p a = q) (hq0 : 0 < q) (N : ℕ) (hN : 1 ≤ N) :
    |tpE p N (fun ω => cnt S ω / N * log (cnt S ω / N)) - q * log q - (1 - q) / (2 * N)| ≤
      (|q * (1 - q) * (1 - 2 * q)| / (6 * q ^ 2) +
        4 * (3 * (q * (1 - q)) ^ 2 + q * (1 - q)) / q ^ 3) / N ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := tp_moments p hsum S q hq N
  have hq1 : q ≤ 1 := by
    rw [← hq, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun a _ _ => hp a
  have hv : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  set G : (Fin N → α) → ℝ := fun ω => cnt S ω - N * q with hG
  set R : (Fin N → α) → ℝ := fun ω => cnt S ω / N * log (cnt S ω / N) -
    (q * log q + (log q + 1) / N * G ω + 1 / (2 * q * N ^ 2) * G ω ^ 2 +
      (-1 / (6 * q ^ 2 * N ^ 3)) * G ω ^ 3 + 0 * G ω ^ 4) with hR_def
  have hsplit : (fun ω => cnt S ω / N * log (cnt S ω / N)) = fun ω =>
      (q * log q + (log q + 1) / N * G ω + 1 / (2 * q * N ^ 2) * G ω ^ 2 +
        (-1 / (6 * q ^ 2 * N ^ 3)) * G ω ^ 3 + 0 * G ω ^ 4) + R ω := by
    funext ω; simp only [hR_def]; ring
  have hR : ∀ ω, |R ω| ≤ 4 / (q ^ 3 * N ^ 4) * G ω ^ 4 := by
    intro ω
    have ht : 0 ≤ cnt S ω / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hT := tp_psi_taylor q (cnt S ω / N) hq0 ht
    have hdiff : cnt S ω / N - q = G ω / N := by
      simp only [hG]; field_simp
    rw [hdiff] at hT
    have e1 : R ω = cnt S ω / N * log (cnt S ω / N) - (q * log q + (log q + 1) * (G ω / N) +
        (G ω / N) ^ 2 / (2 * q) - (G ω / N) ^ 3 / (6 * q ^ 2)) := by
      simp only [hR_def]; ring
    have e2 : 4 * (G ω / N) ^ 4 / q ^ 3 = 4 / (q ^ 3 * N ^ 4) * G ω ^ 4 := by ring
    rw [e1, ← e2]; exact hT
  rw [hsplit, tpE_add, tpE_poly, h0, h1, h2, h3]
  have hRb : |tpE p N R| ≤ 4 / (q ^ 3 * N ^ 4) * tpE p N (fun ω => G ω ^ 4) := by
    rw [← tpE_const_mul]; exact tpE_abs_le p hp N _ _ hR
  rw [h4] at hRb
  have halg : q * log q * 1 + (log q + 1) / N * 0 + 1 / (2 * q * N ^ 2) * (N * (q * (1 - q))) +
      (-1 / (6 * q ^ 2 * N ^ 3)) * (N * (q * (1 - q)) * (1 - 2 * q)) +
      0 * tpE p N (fun ω => G ω ^ 4) + tpE p N R - q * log q - (1 - q) / (2 * N) =
      -(q * (1 - q) * (1 - 2 * q)) / (6 * q ^ 2 * N ^ 2) + tpE p N R := by
    field_simp; ring
  rw [halg]
  have hm4 : 3 * N * (N - 1) * (q * (1 - q)) ^ 2 + N * (q * (1 - q)) * (1 - 3 * (q * (1 - q))) ≤
      (N:ℝ) ^ 2 * (3 * (q * (1 - q)) ^ 2 + q * (1 - q)) := by
    nlinarith [mul_nonneg hv hv, mul_nonneg (mul_nonneg hv hv) hNpos.le,
      mul_nonneg hv (show (0:ℝ) ≤ N * (N - 1) by nlinarith)]
  have hR' : |tpE p N R| ≤ 4 * (3 * (q * (1 - q)) ^ 2 + q * (1 - q)) / q ^ 3 / N ^ 2 := by
    refine hRb.trans ?_
    have e : 4 * (3 * (q * (1 - q)) ^ 2 + q * (1 - q)) / q ^ 3 / N ^ 2 =
        4 / (q ^ 3 * N ^ 4) * ((N:ℝ) ^ 2 * (3 * (q * (1 - q)) ^ 2 + q * (1 - q))) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hm4 (by positivity)
  have hA : |-(q * (1 - q) * (1 - 2 * q)) / (6 * q ^ 2 * N ^ 2)| =
      |q * (1 - q) * (1 - 2 * q)| / (6 * q ^ 2) / N ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 6 * q ^ 2 * N ^ 2)]; ring
  calc _ ≤ |-(q * (1 - q) * (1 - 2 * q)) / (6 * q ^ 2 * N ^ 2)| + |tpE p N R| := abs_add_le _ _
    _ ≤ _ := by rw [hA, add_div]; exact add_le_add le_rfl hR'

private lemma tpE_sub (p : α → ℝ) (N : ℕ) (F G : (Fin N → α) → ℝ) :
    tpE p N (fun ω => F ω - G ω) = tpE p N F - tpE p N G := by
  unfold tpE; rw [← Finset.sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring

private lemma tpE_sum {ι : Type*} (s : Finset ι) (p : α → ℝ) (N : ℕ)
    (F : ι → (Fin N → α) → ℝ) :
    tpE p N (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, tpE p N (F i) := by
  unfold tpE; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

private lemma tp_entropy_term_isBigO [DecidableEq α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) (S : Finset α) (q : ℝ) (hq : ∑ a ∈ S, p a = q) (hq0 : 0 < q) :
    (fun N : ℕ => tpE p N (fun ω => cnt S ω / N * log (cnt S ω / N)) - q * log q -
      (1 - q) / (2 * N)) =O[atTop] (fun N : ℕ => 1 / (N : ℝ) ^ 2) := by
  refine IsBigO.of_bound (|q * (1 - q) * (1 - 2 * q)| / (6 * q ^ 2) +
    4 * (3 * (q * (1 - q)) ^ 2 + q * (1 - q)) / q ^ 3) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / N ^ 2),
    mul_one_div]
  exact tp_entropy_term p hp hsum S q hq hq0 N hN

end Expectation

omit [DecidableEq X] [DecidableEq Y] in
/-- `I(e) = ∑_xy e_xy ln e_xy - ∑_x e_x ln e_x - ∑_y e_y ln e_y` for every nonnegative `e`, with
`0 ln 0 = 0`. -/
private lemma tp_mi_eq (e : X × Y → ℝ) (he : ∀ z, 0 ≤ e z) :
    mutualInformation e = ∑ z, e z * log (e z) -
      ∑ x, (∑ y, e (x, y)) * log (∑ y, e (x, y)) - ∑ y, (∑ x, e (x, y)) * log (∑ x, e (x, y)) := by
  have h1 : ∀ z : X × Y, e z * log (e z / ((∑ y, e (z.1, y)) * ∑ x, e (x, z.2))) =
      e z * log (e z) - e z * log (∑ y, e (z.1, y)) - e z * log (∑ x, e (x, z.2)) := by
    rintro ⟨x, y⟩
    dsimp only
    rcases (he (x, y)).eq_or_lt with h | h
    · rw [← h]; simp
    · have ha : e (x, y) ≤ ∑ y', e (x, y') :=
        Finset.single_le_sum (f := fun y' => e (x, y')) (fun y' _ => he _) (Finset.mem_univ y)
      have hb : e (x, y) ≤ ∑ x', e (x', y) :=
        Finset.single_le_sum (f := fun x' => e (x', y)) (fun x' _ => he _) (Finset.mem_univ x)
      rw [log_div h.ne' (mul_pos (h.trans_le ha) (h.trans_le hb)).ne',
        log_mul (h.trans_le ha).ne' (h.trans_le hb).ne']
      ring
  unfold mutualInformation
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 2
  · rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [← Finset.sum_mul]

omit [Fintype X] in
private lemma tp_card_row {N : ℕ} (ω : Fin N → X × Y) (x : X) :
    ∑ y, ((#{t | ω t = (x, y)} : ℕ) : ℝ) = cnt ({x} ×ˢ univ) ω := by
  unfold cnt
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize ω t = w
  obtain ⟨a, b⟩ := w
  by_cases ha : a = x
  · subst ha; simp [Prod.ext_iff]
  · simp [ha, Ne.symm ha, Prod.ext_iff]

omit [Fintype Y] in
private lemma tp_card_col {N : ℕ} (ω : Fin N → X × Y) (y : Y) :
    ∑ x, ((#{t | ω t = (x, y)} : ℕ) : ℝ) = cnt (univ ×ˢ {y}) ω := by
  unfold cnt
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize ω t = w
  obtain ⟨a, b⟩ := w
  by_cases hb : b = y
  · subst hb; simp [Prod.ext_iff]
  · simp [hb, Ne.symm hb, Prod.ext_iff]

/-- The mean plug-in mutual information is the sum over the cells of the pairs of the means of
`P̂ ln P̂`, minus the same sums over the values of `x` and over those of `y`. -/
private lemma tp_expected_eq (p : X × Y → ℝ) (N : ℕ) :
    expectedPluginMI p N = ∑ z, tpE p N (fun ω => cnt {z} ω / N * log (cnt {z} ω / N)) -
      ∑ x, tpE p N (fun ω => cnt ({x} ×ˢ univ) ω / N * log (cnt ({x} ×ˢ univ) ω / N)) -
      ∑ y, tpE p N (fun ω => cnt (univ ×ˢ {y}) ω / N * log (cnt (univ ×ˢ {y}) ω / N)) := by
  have hω : ∀ ω : Fin N → X × Y, mutualInformation (empirical ω) =
      ∑ z, cnt {z} ω / N * log (cnt {z} ω / N) -
      ∑ x, cnt ({x} ×ˢ univ) ω / N * log (cnt ({x} ×ˢ univ) ω / N) -
      ∑ y, cnt (univ ×ˢ {y}) ω / N * log (cnt (univ ×ˢ {y}) ω / N) := by
    intro ω
    rw [tp_mi_eq (empirical ω) (fun z => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have he : ∀ z, empirical ω z = cnt {z} ω / N := fun z => by simp [empirical, cnt]
    have hr : ∀ x, ∑ y, empirical ω (x, y) = cnt ({x} ×ˢ univ) ω / N := fun x => by
      simp only [empirical]; rw [← Finset.sum_div, tp_card_row]
    have hc : ∀ y, ∑ x, empirical ω (x, y) = cnt (univ ×ˢ {y}) ω / N := fun y => by
      simp only [empirical]; rw [← Finset.sum_div, tp_card_col]
    simp only [hr, hc]
    simp only [he]
  show tpE p N (fun ω => mutualInformation (empirical ω)) = _
  simp only [hω]
  rw [tpE_sub, tpE_sub, tpE_sum, tpE_sum, tpE_sum]

/-- The bias of the plug-in mutual information (`claim:mi_bias`, as Peixoto 2012 cites it): for a
distribution `p` with every pair of values
of positive probability, `E[Î_N] - I(p) = (X - 1)(Y - 1) / (2N) + O(1/N²)`.

Proof: the expansion of the plug-in entropy (Miller 1955, Harris 1975). `Î_N` is the plug-in
entropy of each marginal minus that of the pairs, each a sum over the cells of `-P̂ ln P̂`, `P̂` the
proportion of the samples in the cell, a binomial proportion of mean `q > 0`. The expansion of
`t ln t` at `q` to third order, with a remainder at most `4 (t - q)⁴ / q³` on `t ≥ 0`, and the
binomial central moments `E[(P̂ - q)²] = q(1 - q)/N`, `E[(P̂ - q)³] = O(1/N²)` and
`E[(P̂ - q)⁴] = O(1/N²)`, give `E[P̂ ln P̂] = q ln q + (1 - q)/(2N) + O(1/N²)`. A plug-in entropy
over `m` cells summing to `1` is then biased by `-(m - 1)/(2N) + O(1/N²)`, and
`(XY - 1) - (X - 1) - (Y - 1) = (X - 1)(Y - 1)`. -/
theorem bias (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    (fun N : ℕ => expectedPluginMI p N - mutualInformation p -
        ((Fintype.card X : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1) / (2 * N)) =O[atTop]
      (fun N : ℕ => 1 / (N : ℝ) ^ 2) := by
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp z).le
  have hne : Nonempty (X × Y) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.univ_eq_empty] at hsum
  obtain ⟨⟨x0, y0⟩⟩ := hne
  have : Nonempty X := ⟨x0⟩
  have : Nonempty Y := ⟨y0⟩
  have hrow : ∀ x, ∑ w ∈ {x} ×ˢ (univ : Finset Y), p w = ∑ y, p (x, y) := fun x => by
    rw [Finset.sum_product, Finset.sum_singleton]
  have hcol : ∀ y, ∑ w ∈ (univ : Finset X) ×ˢ {y}, p w = ∑ x, p (x, y) := fun y => by
    rw [Finset.sum_product]; simp
  have hz := fun z => tp_entropy_term_isBigO p hp0 hsum {z} (p z) (by simp) (hp z)
  have hx := fun x => tp_entropy_term_isBigO p hp0 hsum ({x} ×ˢ univ) (∑ y, p (x, y)) (hrow x)
    (Finset.sum_pos (fun y _ => hp _) univ_nonempty)
  have hy := fun y => tp_entropy_term_isBigO p hp0 hsum (univ ×ˢ {y}) (∑ x, p (x, y)) (hcol y)
    (Finset.sum_pos (fun x _ => hp _) univ_nonempty)
  refine (((IsBigO.fun_sum (s := univ) fun z _ => hz z).sub
    (IsBigO.fun_sum (s := univ) fun x _ => hx x)).sub
    (IsBigO.fun_sum (s := univ) fun y _ => hy y)).congr_left fun N => ?_
  have c1 : ∑ z : X × Y, (1 - p z) / (2 * N) =
      ((Fintype.card X : ℝ) * Fintype.card Y - 1) / (2 * N) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]; simp [Fintype.card_prod]
  have c2 : ∑ x : X, (1 - ∑ y, p (x, y)) / (2 * N) = ((Fintype.card X : ℝ) - 1) / (2 * N) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Fintype.sum_prod_type, hsum]; simp
  have c3 : ∑ y : Y, (1 - ∑ x, p (x, y)) / (2 * N) = ((Fintype.card Y : ℝ) - 1) / (2 * N) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_comm, ← Fintype.sum_prod_type, hsum]
    simp
  simp only [Finset.sum_sub_distrib]
  rw [c1, c2, c3, tp_expected_eq, tp_mi_eq p hp0]
  ring

end External.TrevesPanzeri1995
