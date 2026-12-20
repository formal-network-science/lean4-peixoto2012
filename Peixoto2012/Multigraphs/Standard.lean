module

public import Peixoto2012.SimpleGraphs.Standard
public import Peixoto2012.Multigraphs.Count
public import Mathlib.Data.Nat.Choose.Cast

/-! # Sec. IV: multigraphs, the standard stochastic blockmodel

Multigraphs have parallel edges and self-loops; a self-loop adds `2` to the diagonal of the
matrix of edge counts, so that `e_rr` is twice the number of edges inside block `r`, self-loops
included. The places for an edge inside block `r` are the `((n_r, 2)) = n_r (n_r + 1) / 2`
unordered pairs of vertices of `r`, self-pairs included.

The entropy of the ensemble of multigraphs with given block counts (the counts are in
`Peixoto2012.Multigraphs.Count`): Eq. (24) with explicit error bounds, the expansion (25)
(with the factor `1/2` before the last sum, which the paper misprints), the sparse form (26), and
the directed ensemble, Eq. (28). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- The error term of Eq. (24): `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr / (2 n_r)`. -/
noncomputable def stirlingErrorMultigraph [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (1 + 2 * log (1 + n r * n s + e r s)) + ∑ r, (e r r : ℝ) / (2 * n r)

/-- The alternating series of Eq. (25):
`∑_rs n_r n_s ∑_{l ≥ 1} (-1)^{l+1} (e_rs/(n_r n_s))^{l+1} / (l (l+1))`. -/
noncomputable def alternatingSeriesSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (n r * n s : ℝ) *
    ∑' l : ℕ, (-1) ^ l * ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2))

/-! ### Auxiliary bounds -/

/-- The multiset coefficient `((M, m)) = C(M + m - 1, m)` against
`g(M, m) = (M + m) H(M / (M + m))`, for `M ≥ 1`:
`g - 1 - 2 ln (M + m) ≤ ln ((M, m)) ≤ g`. Stirling's bounds give `C(T - 1, m)` within
`ln T` of `(T - 1) H(m / (T - 1))`, with `T = M + m`; this is at most `g`
(`t ↦ t H(m/t)` is monotone), and at least `g - 1 - ln T`, because
`T ln T - (T - 1) ln (T - 1) ≤ 1 + ln T` and `(M - 1) ln (M - 1) ≤ M ln M`. -/
lemma ent_multichoose_bounds (M m : ℕ) (hM : 1 ≤ M) :
    log (M.multichoose m) ≤ ((M : ℝ) + m) * binEntropy (M / ((M : ℝ) + m)) ∧
      ((M : ℝ) + m) * binEntropy (M / ((M : ℝ) + m)) - (1 + 2 * log ((M : ℝ) + m)) ≤
        log (M.multichoose m) := by
  rw [Nat.multichoose_eq]
  have hmN : m ≤ M + m - 1 := by omega
  have hNr : ((M + m - 1 : ℕ) : ℝ) = (M : ℝ) + m - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M + m)]; push_cast; ring
  have hst := stirling_binom hmN
  rw [hNr] at hst
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT : (0 : ℝ) < M + m := by linarith
  have hsym : binEntropy (M / ((M : ℝ) + m)) = binEntropy (m / ((M : ℝ) + m)) := by
    rw [← binEntropy_one_sub]; congr 1; field_simp; ring
  rw [hsym]
  have hmono := mul_binEntropy_div_le_mul_binEntropy_div hm0
    (by linarith : (m : ℝ) ≤ M + m - 1) (by linarith : (M : ℝ) + m - 1 ≤ M + m)
  have hgap : ((M : ℝ) + m) * binEntropy (m / ((M : ℝ) + m)) -
      ((M : ℝ) + m - 1) * binEntropy (m / ((M : ℝ) + m - 1)) ≤ 1 + log ((M : ℝ) + m) := by
    rw [ent_mul_binEntropy_div hm0 (by linarith), ent_mul_binEntropy_div hm0 (by linarith)]
    have h1 := ent_tangent hT (by linarith : (0 : ℝ) ≤ M + m - 1)
    have h2 : ((M : ℝ) - 1) * log ((M : ℝ) - 1) ≤ (M : ℝ) * log M := by
      rcases hM1.eq_or_lt with h | h
      · rw [← h]; simp
      · have hpos : 0 < (M : ℝ) - 1 := by linarith
        have hl : log ((M : ℝ) - 1) ≤ log M := log_le_log hpos (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hl hpos.le, log_nonneg hM1]
    have e1 : (M : ℝ) + m - m = M := by ring
    have e2 : (M : ℝ) + m - 1 - m = M - 1 := by ring
    rw [e1, e2]
    linarith
  have hlogN : log ((M : ℝ) + m - 1 + 1) = log ((M : ℝ) + m) := by ring_nf
  rw [hlogN] at hst
  constructor
  · linarith [hst.2]
  · linarith [hst.1]

/-- A factor `((M, m))` of Eqs. (23) and (27) against its term of Eqs. (24) and (28):
`|ln ((M, m)) - (M + m) H(M / (M + m))| ≤ 1 + 2 ln (1 + M + m)`, when `m = 0` if `M = 0`. -/
lemma ent_multichoose_abs (M m : ℕ) (hne : M = 0 → m = 0) :
    |log (M.multichoose m) - ((M : ℝ) + m) * binEntropy (M / ((M : ℝ) + m))| ≤
      1 + 2 * log (1 + M + m) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain rfl := hne rfl
    simp [Nat.multichoose_zero_right]
  · obtain ⟨h1, h2⟩ := ent_multichoose_bounds M m hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hl : log ((M : ℝ) + m) ≤ log (1 + M + m) := log_le_log (by linarith) (by linarith)
    have hl0 : 0 ≤ log (1 + (M : ℝ) + m) := log_nonneg (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- The diagonal factor of Eq. (23), `Ω_rr = (( ((n, 2)), e/2 ))`, against the diagonal term of
Eq. (24), `(1/2) (n² + e) H(n² / (n² + e))`, which has `n² / 2` places for the `e / 2` edges
instead of `((n, 2)) = n (n + 1) / 2`. With `G(X) = (X + k) H(k / (X + k))` and `k = e / 2`, the
term is `G(n² / 2) ≤ G(n (n + 1) / 2)`, and the convexity of `x ↦ x ln x` bounds the difference
by `(n / 2) ln ((n (n + 1) / 2 + k) / (n² / 2)) ≤ 1/2 + k / n`. -/
lemma ent_multi_diag {n e : ℕ} (he : Even e) (hne : n = 0 → e = 0) :
    |log ((n.multichoose 2).multichoose (e / 2)) -
        (1 / 2) * (((n : ℝ) * n + e) * binEntropy (n * n / ((n : ℝ) * n + e)))| ≤
      (1 + 2 * log (1 + n * n + e)) + e / (2 * n) := by
  obtain ⟨k, rfl⟩ := he
  have hk2 : (k + k) / 2 = k := by omega
  rw [hk2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by have := hne rfl; omega
    simp [Nat.multichoose_zero_right]
  · push_cast
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hMr : ((n.multichoose 2 : ℕ) : ℝ) = n * (n + 1) / 2 := by
      rw [Nat.multichoose_eq, show n + 2 - 1 = n + 1 by omega, Nat.cast_choose_two]
      push_cast; ring
    have hM1 : 1 ≤ n.multichoose 2 := by
      have : (1 : ℝ) ≤ (n.multichoose 2 : ℕ) := by rw [hMr]; nlinarith
      exact_mod_cast this
    obtain ⟨hu, hl⟩ := ent_multichoose_bounds (n.multichoose 2) k hM1
    rw [hMr] at hu hl
    set Mr : ℝ := (n : ℝ) * (n + 1) / 2 with hMr_def
    set Bp : ℝ := (n : ℝ) * n / 2 with hBp_def
    have hBp : 0 < Bp := by positivity
    have hMB : Mr - Bp = n / 2 := by rw [hMr_def, hBp_def]; ring
    have hMk : 0 < Mr + k := by rw [hMr_def]; positivity
    have hsymM : (Mr + k) * binEntropy (Mr / (Mr + k)) = (Mr + k) * binEntropy (k / (Mr + k)) := by
      congr 1; rw [← binEntropy_one_sub]; congr 1; field_simp; ring
    rw [hsymM] at hu hl
    have hc : (1 / 2) * (((n : ℝ) * n + (k + k)) * binEntropy (n * n / ((n : ℝ) * n + (k + k)))) =
        (Bp + k) * binEntropy (k / (Bp + k)) := by
      have : (n : ℝ) * n / ((n : ℝ) * n + (k + k)) = 1 - k / (Bp + k) := by
        rw [hBp_def]; field_simp; ring
      rw [this, binEntropy_one_sub, hBp_def]; ring
    rw [hc]
    have hmono : (Bp + k) * binEntropy (k / (Bp + k)) ≤ (Mr + k) * binEntropy (k / (Mr + k)) :=
      mul_binEntropy_div_le_mul_binEntropy_div hk0 (by linarith) (by linarith)
    have hgap : (Mr + k) * binEntropy (k / (Mr + k)) - (Bp + k) * binEntropy (k / (Bp + k)) ≤
        1 / 2 + k / n := by
      rw [ent_mul_binEntropy_div hk0 (by linarith), ent_mul_binEntropy_div hk0 (by linarith),
        add_sub_cancel_right, add_sub_cancel_right]
      have t1 := ent_tangent (x := Mr + k) (y := Bp + k) (by linarith) (by linarith)
      have t2 := ent_tangent (x := Bp) (y := Mr) hBp (by linarith)
      have hlog := log_le_sub_one_of_pos (div_pos (by linarith : 0 < Mr + k) hBp)
      rw [log_div (by linarith) hBp.ne'] at hlog
      have hprod := mul_le_mul_of_nonneg_left hlog (by rw [hMB]; positivity : 0 ≤ Mr - Bp)
      have heq : (Mr - Bp) * ((Mr + k) / Bp - 1) = 1 / 2 + k / n := by
        rw [hMr_def, hBp_def]; field_simp; ring
      rw [heq] at hprod
      linarith
    have hlogM : log (Mr + k) ≤ log (1 + n * n + (k + k)) :=
      log_le_log (by linarith) (by rw [hMr_def]; nlinarith)
    have hl0 : 0 ≤ log (1 + (n : ℝ) * n + (k + k)) := log_nonneg (by nlinarith)
    have hek : ((k : ℝ) + k) / (2 * n) = k / n := by field_simp; ring
    have hkn : 0 ≤ (k : ℝ) / n := by positivity
    rw [hek, abs_le]
    constructor <;> linarith

/-- The series form of a term of Eq. (25) for `0 ≤ k ≤ N`:
`(N + k) H(N / (N + k)) = k - k ln (k/N) + N ∑_{l ≥ 1} (-1)^{l+1} (k/N)^{l+1} / (l (l+1))`,
from `(N + k) H(N / (N + k)) = N [(1 + x) ln (1 + x) - x ln x]` with `x = k / N`. -/
lemma ent_mul_binEntropy_eq_alt {N k : ℝ} (hk : 0 ≤ k) (hkN : k ≤ N) :
    (N + k) * binEntropy (N / (N + k)) =
      k - k * log (k / N) + N * ∑' l : ℕ, (-1) ^ l * (k / N) ^ (l + 2) / ((l + 1) * (l + 2)) := by
  rcases (hk.trans hkN).eq_or_lt with hN | hN
  · subst hN
    obtain rfl : k = 0 := le_antisymm hkN hk
    simp
  · have hx0 : 0 ≤ k / N := div_nonneg hk hN.le
    have hx1 : k / N ≤ 1 := div_le_one_of_le₀ hkN hN.le
    rw [(hasSum_neg_one_pow_mul_pow_div_mul_add_one hx0 hx1).tsum_eq,
      ent_mul_binEntropy_div hN.le (by linarith : N ≤ N + k), show N + k - N = k by ring]
    have h1 : 1 + k / N = (N + k) / N := by field_simp
    rw [h1, ent_mul_log_div k hN.ne', log_div (by linarith : N + k ≠ 0) hN.ne']
    field_simp
    ring

/-- A term of the alternating series of Eq. (25) lies in `[0, e² / (2 n_r n_s)]`. -/
lemma ent_alt_term {nr ns ers : ℕ} (h : ers ≤ nr * ns) :
    0 ≤ (nr * ns : ℝ) *
        ∑' l : ℕ, (-1) ^ l * ((ers : ℝ) / (nr * ns)) ^ (l + 2) / ((l + 1) * (l + 2)) ∧
      (nr * ns : ℝ) *
          ∑' l : ℕ, (-1) ^ l * ((ers : ℝ) / (nr * ns)) ^ (l + 2) / ((l + 1) * (l + 2)) ≤
        (1 / 2) * ((ers : ℝ) ^ 2 / (nr * ns)) := by
  rcases Nat.eq_zero_or_pos (nr * ns) with h0 | h0
  · obtain rfl : ers = 0 := by omega
    have h0' : (nr : ℝ) * ns = 0 := by exact_mod_cast h0
    simp [h0']
  · have hN : (0 : ℝ) < nr * ns := by exact_mod_cast h0
    have hx0 : 0 ≤ (ers : ℝ) / (nr * ns) := by positivity
    have hx1 : (ers : ℝ) / (nr * ns) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) hN.le
    obtain ⟨hlo, hhi⟩ := tsum_neg_one_pow_mul_pow_div_mul_add_one_mem hx0 hx1
    have e1 : (1 / 2) * ((ers : ℝ) ^ 2 / (nr * ns)) =
        (nr * ns) * (((ers : ℝ) / (nr * ns)) ^ 2 / 2) := by
      field_simp
    rw [e1]
    exact ⟨mul_nonneg hN.le hlo, mul_le_mul_of_nonneg_left hhi hN.le⟩

section Entropy

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (24)** (`eq:sm_exact`): `S_m = ln Ω ≅ (1/2) ∑_rs (n_r n_s + e_rs) H(n_r n_s / (n_r n_s +
e_rs))`, within `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr / (2 n_r)`. The parameters are
those of a nonempty ensemble: no edge between blocks of which one is empty. -/
theorem equation24 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    |log (multigraphCount b e) - compactMultigraph (blockSize b) e| ≤
      stirlingErrorMultigraph (blockSize b) e := by
  let : LinearOrder β := LinearOrder.lift' _ (Fintype.equivFin β).injective
  set n := blockSize b with hn
  have hcount := equation23 b he
  have hmc_pos : ∀ M m : ℕ, (M = 0 → m = 0) → M.multichoose m ≠ 0 := by
    intro M m h
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [h rfl, Nat.multichoose_zero_right]; exact one_ne_zero
    · rw [Nat.multichoose_eq]; exact (Nat.choose_pos (by omega)).ne'
  have hdne : ∀ r, n r = 0 → e r r = 0 := fun r h => hne r r (by rw [h, zero_mul])
  have hpos1 : ∀ r, ∀ s ∈ univ.filter (· < r), ((n r * n s).multichoose (e r s) : ℝ) ≠ 0 :=
    fun r s _ => by exact_mod_cast hmc_pos _ _ (hne r s)
  have hpos2 : ∀ r ∈ (univ : Finset β),
      (((n r).multichoose 2).multichoose (e r r / 2) : ℝ) ≠ 0 := by
    intro r _
    refine Nat.cast_ne_zero.mpr (hmc_pos _ _ fun h => ?_)
    have h0 : n r = 0 := by
      by_contra h0
      rw [Nat.multichoose_eq] at h
      exact (Nat.choose_pos (by omega)).ne' h
    rw [hdne r h0]
  have hlog : log (multigraphCount b e) =
      ∑ r, ∑ s with s < r, log ((n r * n s).multichoose (e r s) : ℝ) +
        ∑ r, log (((n r).multichoose 2).multichoose (e r r / 2) : ℝ) := by
    rw [hcount, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    rw [log_mul (prod_ne_zero_iff.mpr fun r _ => by
        rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos1 r))
      (prod_ne_zero_iff.mpr hpos2)]
    rw [log_prod (fun r _ => by rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos1 r)),
      log_prod hpos2]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, log_prod (hpos1 r)]
  set c : β → β → ℝ := fun r s =>
    ((n r * n s : ℝ) + e r s) * binEntropy (n r * n s / ((n r * n s : ℝ) + e r s)) with hc
  have hsym : ∀ r s, c r s = c s r := by
    intro r s; simp only [hc]; rw [he.1 r s, mul_comm (n r : ℝ)]
  have hsplit := ent_sum_symm c hsym
  have hcomp : compactMultigraph n e = (1 / 2) * ∑ r, ∑ s, c r s := rfl
  set err : β → β → ℝ := fun r s => 1 + 2 * log (1 + n r * n s + e r s) with herr
  have herr0 : ∀ r s, 0 ≤ err r s := fun r s => by
    have : 0 ≤ log (1 + (n r : ℝ) * n s + e r s) := log_nonneg (by
      have : (0 : ℝ) ≤ (n r : ℝ) * n s := by positivity
      have : (0 : ℝ) ≤ e r s := Nat.cast_nonneg _
      linarith)
    simp only [herr]; linarith
  have hoffb : ∀ r s, |log ((n r * n s).multichoose (e r s) : ℝ) - c r s| ≤ err r s := by
    intro r s
    have h := ent_multichoose_abs (n r * n s) (e r s) (hne r s)
    push_cast at h
    exact h
  have hdb : ∀ r, |log (((n r).multichoose 2).multichoose (e r r / 2) : ℝ) - (1 / 2) * c r r| ≤
      err r r + (e r r : ℝ) / (2 * n r) := fun r => ent_multi_diag (he.2 r) (hdne r)
  have hdiff : log (multigraphCount b e) - compactMultigraph n e =
      ∑ r, ∑ s with s < r, (log ((n r * n s).multichoose (e r s) : ℝ) - c r s) +
        ∑ r, (log (((n r).multichoose 2).multichoose (e r r / 2) : ℝ) - (1 / 2) * c r r) := by
    rw [hlog, hcomp, hsplit, mul_sum]
    simp only [sum_sub_distrib]
    ring
  have S5 := ent_sum_lt_add_diag_le err herr0
  rw [hdiff]
  calc _ ≤ |∑ r, ∑ s with s < r, (log ((n r * n s).multichoose (e r s) : ℝ) - c r s)| +
        |∑ r, (log (((n r).multichoose 2).multichoose (e r r / 2) : ℝ) - (1 / 2) * c r r)| :=
        abs_add_le _ _
    _ ≤ ∑ r, ∑ s with s < r, err r s + ∑ r, (err r r + (e r r : ℝ) / (2 * n r)) := by
        gcongr
        · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hoffb r s))
        · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => hdb r)
    _ ≤ stirlingErrorMultigraph n e := by
        rw [stirlingErrorMultigraph, sum_add_distrib]
        linarith

/-- **Eq. (28)** (`eq:dms`): `ln Ω ≅ ∑_rs (n_r n_s + e_rs) H(n_r n_s / (n_r n_s + e_rs))` for
directed multigraphs, within `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs))`. -/
theorem equation28 (b : V → β) {e : β → β → ℕ}
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    |log (directedMultigraphCount b e) - compactDirectedMultigraph (blockSize b) e| ≤
      ∑ r, ∑ s, (1 + 2 * log (1 + blockSize b r * blockSize b s + e r s)) := by
  set n := blockSize b with hn
  have hpos : ∀ r, ∀ s ∈ (univ : Finset β), ((n r * n s).multichoose (e r s) : ℝ) ≠ 0 := by
    intro r s _
    refine Nat.cast_ne_zero.mpr ?_
    rcases Nat.eq_zero_or_pos (n r * n s) with h0 | h0
    · rw [h0, hne r s h0, Nat.multichoose_zero_right]; exact one_ne_zero
    · rw [Nat.multichoose_eq]; exact (Nat.choose_pos (by omega)).ne'
  have hlog : log (directedMultigraphCount b e) =
      ∑ r, ∑ s, log ((n r * n s).multichoose (e r s) : ℝ) := by
    rw [equation27 b e, Nat.cast_prod,
      log_prod (fun r _ => by rw [Nat.cast_prod]; exact prod_ne_zero_iff.mpr (hpos r))]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, log_prod (hpos r)]
  have hb : ∀ r s, |log ((n r * n s).multichoose (e r s) : ℝ) -
      ((n r * n s : ℝ) + e r s) * binEntropy (n r * n s / ((n r * n s : ℝ) + e r s))| ≤
        1 + 2 * log (1 + n r * n s + e r s) := by
    intro r s
    have h := ent_multichoose_abs (n r * n s) (e r s) (hne r s)
    push_cast at h
    exact h
  rw [hlog, compactDirectedMultigraph, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hb r s))

end Entropy

section Expansion

variable [Fintype β]

/-- **Eq. (25)** (`eq:sm_expanded`): for `e_rs ≤ n_r n_s`, the right-hand side of Eq. (24) equals
`E - (1/2) ∑_rs e_rs ln (e_rs / (n_r n_s)) + (1/2) ∑_rs n_r n_s ∑_{l ≥ 1} (-1)^{l+1}
(e_rs/(n_r n_s))^{l+1} / (l (l+1))`. Correction of a misprint of the paper: it omits the factor
`1/2` before the last sum (its Eq. (33) has it, and the derivation gives it). -/
theorem equation25 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactMultigraph n e =
      undirectedEdges e - (1 / 2) * edgeLogSum n e + (1 / 2) * alternatingSeriesSum n e := by
  have key : ∀ r s,
      ((n r * n s : ℝ) + e r s) * binEntropy (n r * n s / ((n r * n s : ℝ) + e r s)) =
        (e r s : ℝ) - e r s * log (e r s / (n r * n s)) + (n r * n s : ℝ) *
          ∑' l : ℕ, (-1) ^ l * ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s => ent_mul_binEntropy_eq_alt (Nat.cast_nonneg _) (by exact_mod_cast h r s)
  simp only [compactMultigraph, undirectedEdges, edgeLogSum, alternatingSeriesSum, key,
    sum_add_distrib, sum_sub_distrib]
  ring

/-- **Eq. (26)** (`eq:sm`): dropping the last term of Eq. (25) gives Eq. (7); the dropped term
lies in `[0, (1/4) ∑_rs e_rs² / (n_r n_s)]`. -/
theorem equation26 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    sparseSimple n e ≤ compactMultigraph n e ∧
      compactMultigraph n e ≤
        sparseSimple n e + (1 / 4) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
  have h25 := equation25 n h
  have hlo : 0 ≤ alternatingSeriesSum n e :=
    sum_nonneg fun r _ => sum_nonneg fun s _ => (ent_alt_term (h r s)).1
  have hhi : alternatingSeriesSum n e ≤ (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
    rw [mul_sum]
    exact sum_le_sum fun r _ => by
      rw [mul_sum]; exact sum_le_sum fun s _ => (ent_alt_term (h r s)).2
  unfold sparseSimple
  constructor <;> linarith

/-- Eq. (28) is twice the right-hand side of Eq. (24) on the same matrix. -/
lemma compactDirectedMultigraph_eq_two_mul (n : β → ℕ) (e : β → β → ℕ) :
    compactDirectedMultigraph n e = 2 * compactMultigraph n e := by
  rw [compactDirectedMultigraph, compactMultigraph]
  ring

/-- The directed form of Eq. (25) (`claim:dir_multi_variants`), without the factor `1/2`.
Eq. (28) and `E = ∑_rs e_rs` are twice their undirected forms on the same matrix, and Eq. (25)
holds for every matrix, symmetric or not. -/
theorem equation25_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactDirectedMultigraph n e =
      directedEdges e - edgeLogSum n e + alternatingSeriesSum n e := by
  rw [compactDirectedMultigraph_eq_two_mul, directedEdges_eq_two_mul, equation25 n h]
  ring

/-- The directed form of Eq. (26) (`claim:dir_multi_variants`): twice Eq. (26) on the same
matrix. -/
theorem equation26_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    sparseDirected n e ≤ compactDirectedMultigraph n e ∧
      compactDirectedMultigraph n e ≤
        sparseDirected n e + (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
  have h26 := equation26 n h
  rw [compactDirectedMultigraph_eq_two_mul, sparseDirected_eq_two_mul]
  constructor <;> linarith [h26.1, h26.2]

end Expansion

end Peixoto2012
