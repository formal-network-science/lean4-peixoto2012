module

public import Peixoto2012.Multigraphs.Standard
public import Peixoto2012.SimpleGraphs.SoftDegree

/-! # Sec. IV A: multigraphs, degree-corrected ensembles with "soft" constraints

As for simple graphs (Sec. III B), on the refined blocks `(r, κ)`: Eq. (29) is Eq. (24) on the
refined blocks; maximizing it under (13)-(14) gives the system (30)-(32); at the classical limit
(15) it is Eq. (33), exactly; in the sparse limit (33) is (18) up to `ε E`; the simple and
multigraph ensembles differ already in the classical limit (the footnote on "fermionic" and
"bosonic" ensembles); and the directed form (34). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- Eq. (29) as a function of a real matrix `x`:
`(1/2) ∑_ab (n_a n_b + x_ab) H(n_a n_b / (n_a n_b + x_ab))`. -/
noncomputable def softMultigraphEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ) (x : ι → ι → ℝ) :
    ℝ :=
  (1 / 2) * ∑ a, ∑ c, (n a * n c + x a c) * binEntropy (n a * n c / (n a * n c + x a c))

/-- The directed form: `∑_ab (n_a n_b + x_ab) H(n_a n_b / (n_a n_b + x_ab))`. -/
noncomputable def softDirectedMultigraphEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ)
    (x : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ c, (n a * n c + x a c) * binEntropy (n a * n c / (n a * n c + x a c))

/-- The right-hand side of Eq. (33): Eq. (16) with the alternating series. -/
noncomputable def softMultigraphClassical (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) +
    (1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))

/-- **Eq. (29)** (`eq:smd`): the soft degree-corrected multigraph ensemble is the standard one on
the refined blocks, so Eq. (24) holds for it. Correction of a misprint of the paper: it prints
`n_(n,κ)` for `n_(r,κ)`. -/
theorem equation29 {V : Type*} [Fintype V] [DecidableEq V] (b : V → β) (d : V → K)
    {e : β × K → β × K → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ a c, blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c = 0 →
      e a c = 0) :
    |log (multigraphCount (fun i => (b i, d i)) e) -
        compactMultigraph (blockSize (fun i => (b i, d i))) e| ≤
      stirlingErrorMultigraph (blockSize (fun i => (b i, d i))) e :=
  equation24 _ he hne

/-- Eq. (29) as a function of a real matrix agrees with Eq. (24) at natural block counts. -/
theorem softMultigraphEntropy_cast {ι : Type*} [Fintype ι] (n : ι → ℕ) (e : ι → ι → ℕ) :
    softMultigraphEntropy (fun a => (n a : ℝ)) (fun a c => (e a c : ℝ)) = compactMultigraph n e :=
  rfl

/-- The directed soft multigraph ensemble is the directed standard one on the refined blocks, so
Eq. (28) holds for it (`claim:dir_soft_multi`, "an expression equivalent to Eq. (29)"). -/
theorem equation29_directed {V : Type*} [Fintype V] [DecidableEq V] (b : V → β) (d : V → K)
    {e : β × K → β × K → ℕ}
    (hne : ∀ a c, blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c = 0 →
      e a c = 0) :
    |log (directedMultigraphCount (fun i => (b i, d i)) e) -
        compactDirectedMultigraph (blockSize (fun i => (b i, d i))) e| ≤
      ∑ a, ∑ c, (1 + 2 * log (1 + blockSize (fun i => (b i, d i)) a *
        blockSize (fun i => (b i, d i)) c + e a c)) :=
  equation28 _ hne

/-- The directed form of Eq. (29) as a function of a real matrix agrees with Eq. (28) at natural
block counts. -/
theorem softDirectedMultigraphEntropy_cast {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (e : ι → ι → ℕ) :
    softDirectedMultigraphEntropy (fun a => (n a : ℝ)) (fun a c => (e a c : ℝ)) =
      compactDirectedMultigraph n e :=
  rfl

/-- One term of Eq. (29) at the classical limit, by the series form of a term of Eq. (25)
(`ent_mul_binEntropy_eq_alt`): with `y = c p q ≤ 1` and `x = N y`, `(N + x) H(N / (N + x))
 = x - x ln c - x ln p - x ln q + N ∑_{l ≥ 1} (-1)^{l+1} y^{l+1} / (l (l+1))`. -/
private theorem term_multi {N c p q : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q)
    (h1 : 0 < N → c * p * q ≤ 1) :
    (N + N * (c * p * q)) * binEntropy (N / (N + N * (c * p * q))) =
      N * (c * p * q) - N * (c * p * q) * log c - N * (c * p * q) * log p -
        N * (c * p * q) * log q +
        N * ∑' l : ℕ, (-1) ^ l * (c * p * q) ^ (l + 2) / ((l + 1) * (l + 2)) := by
  rcases hN.lt_or_eq with hN | rfl
  · have hy : 0 ≤ c * p * q := by positivity
    rw [ent_mul_binEntropy_eq_alt (by positivity) (by nlinarith [h1 hN]),
      mul_div_cancel_left₀ _ hN.ne']
    rcases hc.lt_or_eq with hc | rfl
    · rw [log_mul (by positivity) hq.ne', log_mul hc.ne' hp.ne']; ring
    · simp
  · simp

omit [DecidableEq β] [DecidableEq K] in
/-- Eq. (29) at a matrix of the classical form `x_ab = n_a n_b c_rs p_κ q_κ'` with
`c_rs p_κ q_κ' ≤ 1` for the labels present:
`∑_ab (n_a n_b + x_ab) H(n_a n_b/(n_a n_b + x_ab)) = ∑ x - ∑ x ln c - ∑ x ln p - ∑ x ln q
 + ∑_rs ∑_l (-1)^l c_rs^{l+2} (∑_κ n_(r,κ) p_κ^{l+2}) (∑_κ n_(s,κ) q_κ^{l+2}) / ((l+1)(l+2))`. -/
private theorem sum_entropy_multi {n : β × K → ℝ} (hn : ∀ a, 0 ≤ n a) {c : β → β → ℝ}
    (hc : ∀ r s, 0 ≤ c r s) {p q : K → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    {X : β × K → β × K → ℝ} (hX : ∀ a b, X a b = n a * n b * (c a.1 b.1 * p a.2 * q b.2))
    (h1 : ∀ a b, 0 < n a → 0 < n b → c a.1 b.1 * p a.2 * q b.2 ≤ 1) :
    ∑ a, ∑ b, (n a * n b + X a b) * binEntropy (n a * n b / (n a * n b + X a b)) =
      ∑ a, ∑ b, X a b - ∑ a, ∑ b, X a b * log (c a.1 b.1) - ∑ a, ∑ b, X a b * log (p a.2) -
        ∑ a, ∑ b, X a b * log (q b.2) +
        ∑ r, ∑ s, ∑' l : ℕ, (-1) ^ l * c r s ^ (l + 2) * (∑ k, n (r, k) * p k ^ (l + 2)) *
          (∑ k, n (s, k) * q k ^ (l + 2)) / ((l + 1) * (l + 2)) := by
  have hpt : ∀ a b, (n a * n b + X a b) * binEntropy (n a * n b / (n a * n b + X a b)) =
      X a b - X a b * log (c a.1 b.1) - X a b * log (p a.2) - X a b * log (q b.2) +
        n a * n b * ∑' l : ℕ, (-1) ^ l * (c a.1 b.1 * p a.2 * q b.2) ^ (l + 2) /
          ((l + 1) * (l + 2)) := by
    intro a b
    rw [hX]
    refine term_multi (mul_nonneg (hn a) (hn b)) (hc _ _) (hp _) (hq _) fun h => ?_
    refine h1 a b (lt_of_le_of_ne (hn a) fun ha => ?_) (lt_of_le_of_ne (hn b) fun hb => ?_)
    · rw [← ha, zero_mul] at h; exact lt_irrefl _ h
    · rw [← hb, mul_zero] at h; exact lt_irrefl _ h
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [soft_sum_prod]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact (soft_hasSum_pair (fun l => (-1) ^ l)
    (fun y h0 h1 => (hasSum_neg_one_pow_mul_pow_div_mul_add_one h0 h1).summable)
    (fun k => hn (r, k)) (fun k => hn (s, k)) hp hq (hc r s)
    (fun k k' hk hk' => h1 (r, k) (s, k') hk hk')).tsum_eq.symm

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (33)** (`eq:smsu`): at the classical limit (15), the entropy (29) equals the right-hand
side of Eq. (33), when every argument is at most `1` for the expected degrees present. The series
is that of Eq. (4) at a negative argument, `(1 + y) ln (1 + y) = y + ∑_{l ≥ 1} (-1)^{l+1} y^{l+1} /
(l (l+1))` (`Real.hasSum_neg_one_pow_mul_pow_div_mul_add_one`). -/
theorem equation33 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softMultigraphEntropy n (classicalLimit κ n e) = softMultigraphClassical κ n e := by
  obtain ⟨⟨hsym, h13, h14⟩, -⟩ := equation15 hp
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  have hn_r : ∀ r, coarseSize n r ≠ 0 := fun r =>
    (soft_coarseSize_pos hp.size_nonneg (by rw [hp.consistent]; exact hR r)).ne'
  have hX : ∀ a b, classicalLimit κ n e a b =
      n a * n b * (e a.1 b.1 / (rowSum e a.1 * rowSum e b.1) * κ a.2 * κ b.2) := by
    intro a b; simp only [classicalLimit]; ring
  have h1 : ∀ a b, 0 < n a → 0 < n b →
      e a.1 b.1 / (rowSum e a.1 * rowSum e b.1) * κ a.2 * κ b.2 ≤ 1 := by
    intro a b ha hb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (mul_pos (hR _) (hR _))]
    exact h19 a.1 b.1 a.2 b.2 ha hb
  have hcol : ∀ b, ∑ a, classicalLimit κ n e a b = κ b.2 * n b := fun b => by
    simp only [hsym _ b]; exact h14 b
  have key := sum_entropy_multi hp.size_nonneg
    (c := fun r s => e r s / (rowSum e r * rowSum e s))
    (fun r s => div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hR s)).le)
    hp.degree_pos hp.degree_pos hX h1
  have hE : ∑ a, ∑ b, classicalLimit κ n e a b = ∑ r, ∑ s, e r s := by
    simpa using soft_sum_block _ e (fun _ _ => (1 : ℝ)) h13
  have hL := soft_sum_block _ e (fun r s => log (e r s / (rowSum e r * rowSum e s))) h13
  have hS : ∀ r s, ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      (∑ k, n (r, k) * κ k ^ (l + 2)) * (∑ k, n (s, k) * κ k ^ (l + 2)) / ((l + 1) * (l + 2)) =
      coarseSize n r * coarseSize n s * ∑' l : ℕ, (-1) ^ l *
        (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s => soft_tsum_moment (fun l => (-1) ^ l) κ κ n _ (hn_r r) (hn_r s)
  beta_reduce at key hL
  unfold softMultigraphEntropy softMultigraphClassical
  rw [key, hE, hL, soft_sum_log_row n κ _ h14, soft_sum_log_col n κ _ hcol]
  simp only [hS]
  ring

omit [DecidableEq β] [DecidableEq K] in
/-- In the sparse limit (17), Eq. (33) is approximated by Eq. (18) (`claim:smsu_sparse`): they
differ by at most `ε E`. -/
theorem smsu_sparse {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    {ε : ℝ} (h17 : ∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) :
    |softMultigraphClassical κ n e - softSimpleSparse κ n e| ≤ ε * ((∑ r, ∑ s, e r s) / 2) := by
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  have hcs : ∀ r, 0 ≤ coarseSize n r := fun r => Finset.sum_nonneg fun k _ => hp.size_nonneg (r, k)
  have hM : ∀ r j, 0 ≤ degreeMoment κ n r j := fun r j =>
    div_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp.size_nonneg _) (pow_nonneg (hp.degree_pos k).le _)) (hcs r)
  have hc : ∀ r s, 0 ≤ e r s / (rowSum e r * rowSum e s) := fun r s =>
    div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hR s)).le
  -- each block pair contributes at most `ε e_rs` in absolute value
  have hterm : ∀ r s, |coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))| ≤
        ε * e r s := by
    intro r s
    rw [← tsum_mul_left]
    rw [tsum_congr fun l : ℕ => show coarseSize n r * coarseSize n s *
        ((-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * degreeMoment κ n r (l + 2) *
          degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) =
        (-1) ^ l * (coarseSize n r * coarseSize n s *
          (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2)) / ((l + 1) * (l + 2)) by ring]
    exact soft_abs_tsum_le (w := fun l => (-1) ^ l) (fun _ => by simp)
      (fun l => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hcs r) (hcs s))
        (pow_nonneg (hc r s) _)) (hM r _)) (hM s _)) (h17 r s)
  have hdiff : softMultigraphClassical κ n e - softSimpleSparse κ n e =
      (1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) := by
    unfold softMultigraphClassical softSimpleSparse; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |∑ r, ∑ s, coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))|
      ≤ (1 / 2) * ∑ r, ∑ s, |coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))| := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (1 / 2) * ∑ r, ∑ s, ε * e r s := by
        gcongr with r _ s _
        exact hterm r s
    _ = ε * ((∑ r, ∑ s, e r s) / 2) := by
        simp only [← Finset.mul_sum]; ring

omit [DecidableEq β] [DecidableEq K] in
/-- The footnote on "fermionic" and "bosonic" ensembles for a nonempty set of blocks: (33) exceeds
(16) by `∑_rs n_r n_s ∑_{l odd} (e_rs/(e_r e_s))^{l+1} ⟨κ^{l+1}⟩_r ⟨κ^{l+1}⟩_s / (l (l+1)) > 0`,
which is at most `2 ε E` under (17). The difference is positive because some `e_rs` is positive,
and the term `l = 1` of that block pair is. -/
theorem soft_fermionic_bosonic_of_nonempty [Nonempty β] {κ : K → ℝ} {n : β × K → ℝ}
    {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softMultigraphClassical κ n e - softSimpleClassical κ n e =
        ∑ r, ∑ s, coarseSize n r * coarseSize n s *
          ∑' l : ℕ, (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) ∧
      softSimpleClassical κ n e < softMultigraphClassical κ n e ∧
      ∀ ε : ℝ, (∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
          (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) →
        softMultigraphClassical κ n e - softSimpleClassical κ n e ≤
          2 * ε * ((∑ r, ∑ s, e r s) / 2) := by
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  have hcs : ∀ r, 0 < coarseSize n r := fun r =>
    soft_coarseSize_pos hp.size_nonneg (by rw [hp.consistent]; exact hR r)
  have hM : ∀ r j, 0 ≤ degreeMoment κ n r j := fun r j =>
    div_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp.size_nonneg _) (pow_nonneg (hp.degree_pos k).le _)) (hcs r).le
  have hc : ∀ r s, 0 ≤ e r s / (rowSum e r * rowSum e s) := fun r s =>
    div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hR s)).le
  have ha : ∀ r s (l : ℕ), 0 ≤ (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s l => div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hc r s) _) (hM r _)) (hM s _))
      (by positivity)
  have hw : ∀ l : ℕ, 0 ≤ (1 + (-1) ^ l : ℝ) / 2 ∧ (1 + (-1) ^ l : ℝ) / 2 ≤ 1 := fun l => by
    rcases neg_one_pow_eq_or ℝ l with h | h <;> rw [h] <;> norm_num
  -- the series of (16) converges (Eq. (19)), and so does the alternating one of (33)
  have hsum : ∀ r s, Summable fun l : ℕ => (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) := by
    intro r s
    rcases (hp.nonneg r s).lt_or_eq with hrs | hrs
    · refine (equation19 hp hrs).2.2 fun k k' hk hk' => ?_
      rw [le_div_iff₀ hrs]
      linarith [h19 r s k k' hk hk']
    · simp [← hrs]
  have hsum' : ∀ r s, Summable fun l : ℕ => (-1) ^ l *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) := by
    intro r s
    refine (hsum r s).of_norm_bounded fun l => le_of_eq ?_
    rw [show (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) =
        (-1) ^ l * ((e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) by ring,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (ha r s l)]
  -- combining the two series, block pair by block pair
  have hpair : ∀ r s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) =
      (1 / 2) * (coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) +
      (1 / 2) * (coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) := by
    intro r s
    rw [tsum_congr fun l : ℕ => show (1 + (-1) ^ l) / 2 *
        (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) =
        1 / 2 * ((-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) +
        1 / 2 * ((e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) by ring,
      Summable.tsum_add ((hsum' r s).mul_left _) ((hsum r s).mul_left _), tsum_mul_left,
      tsum_mul_left]
    ring
  have part1 : softMultigraphClassical κ n e - softSimpleClassical κ n e =
      ∑ r, ∑ s, coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) := by
    simp only [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold softMultigraphClassical softSimpleClassical
    ring
  have hterm0 : ∀ r s (l : ℕ), 0 ≤ (1 + (-1) ^ l) / 2 *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) := by
    intro r s l
    rw [show (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) =
        (1 + (-1) ^ l) / 2 * ((e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) by ring]
    exact mul_nonneg (hw l).1 (ha r s l)
  have hsumw : ∀ r s, Summable fun l : ℕ => (1 + (-1) ^ l) / 2 *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) := by
    intro r s
    refine Summable.of_nonneg_of_le (hterm0 r s) (fun l => ?_) (hsum r s)
    rw [show (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) =
        (1 + (-1) ^ l) / 2 * ((e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) by ring]
    exact mul_le_of_le_one_left (ha r s l) (hw l).2
  refine ⟨part1, ?_, fun ε h17 => ?_⟩
  · -- some block pair has `e_rs > 0`, and its term `l = 1` is positive
    rw [← sub_pos, part1]
    obtain ⟨r⟩ := ‹Nonempty β›
    obtain ⟨s, hrs⟩ : ∃ s, 0 < e r s := by
      by_contra hcon
      push Not at hcon
      have : rowSum e r ≤ 0 := Finset.sum_nonpos fun s _ => hcon s
      linarith [hR r]
    have hmom : ∀ t, 0 < degreeMoment κ n t 2 := by
      intro t
      obtain ⟨k, hnk⟩ : ∃ k, 0 < n (t, k) := by
        by_contra hcon
        push Not at hcon
        have : ∑ k, κ k * n (t, k) ≤ 0 := Finset.sum_nonpos fun k _ => by
          have := (hp.degree_pos k).le; have := hcon k; nlinarith
        linarith [hR t, hp.consistent t]
      refine div_pos (Finset.sum_pos' (fun k _ => mul_nonneg (hp.size_nonneg _)
        (pow_nonneg (hp.degree_pos k).le _)) ⟨k, mem_univ k, ?_⟩) (hcs t)
      exact mul_pos hnk (pow_pos (hp.degree_pos k) 2)
    refine Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (hcs r).le (hcs s).le) (tsum_nonneg (hterm0 r s)))
      ⟨r, mem_univ r, Finset.sum_pos' (fun s _ =>
        mul_nonneg (mul_nonneg (hcs r).le (hcs s).le) (tsum_nonneg (hterm0 r s)))
        ⟨s, mem_univ s, ?_⟩⟩
    refine mul_pos (mul_pos (hcs r) (hcs s)) ((hsumw r s).tsum_pos (hterm0 r s) 0 ?_)
    have hc0 : 0 < e r s / (rowSum e r * rowSum e s) := div_pos hrs (mul_pos (hR r) (hR s))
    have := hmom r
    have := hmom s
    norm_num
    positivity
  · -- under (17), every block pair contributes at most `ε e_rs`
    rw [part1]
    have hcs0 : ∀ r, 0 ≤ coarseSize n r := fun r => (hcs r).le
    calc ∑ r, ∑ s, coarseSize n r * coarseSize n s *
          ∑' l : ℕ, (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))
        ≤ ∑ r, ∑ s, ε * e r s := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          refine le_trans (le_abs_self _) ?_
          rw [← tsum_mul_left]
          rw [tsum_congr fun l : ℕ => show coarseSize n r * coarseSize n s *
              ((1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
                degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) =
              (1 + (-1) ^ l) / 2 * (coarseSize n r * coarseSize n s *
                (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
                degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2)) / ((l + 1) * (l + 2))
              by ring]
          exact soft_abs_tsum_le (w := fun l => (1 + (-1) ^ l) / 2)
            (fun l => by rw [abs_of_nonneg (hw l).1]; exact (hw l).2)
            (fun l => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hcs0 r) (hcs0 s))
              (pow_nonneg (hc r s) _)) (hM r _)) (hM s _)) (h17 r s)
      _ = 2 * ε * ((∑ r, ∑ s, e r s) / 2) := by
          simp only [← Finset.mul_sum]; ring

omit [DecidableEq β] [DecidableEq K] in
/-- The classical limit does not make the simple and multigraph ensembles equivalent
(`fn:fermionic`, the footnote to Eq. (15)): (33) exceeds (16) by
`∑_rs n_r n_s ∑_{l odd} (e_rs/(e_r e_s))^{l+1} ⟨κ^{l+1}⟩_r ⟨κ^{l+1}⟩_s / (l (l+1))`, which is
positive as soon as there is an edge; under the sparsity condition (17) the difference is at most
`2 ε E`. -/
theorem fermionic_bosonic {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softMultigraphClassical κ n e - softSimpleClassical κ n e =
        ∑ r, ∑ s, coarseSize n r * coarseSize n s *
          ∑' l : ℕ, (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) ∧
      ((∃ r s, 0 < e r s) → softSimpleClassical κ n e < softMultigraphClassical κ n e) ∧
      ∀ ε : ℝ, (∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
          (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) →
        softMultigraphClassical κ n e - softSimpleClassical κ n e ≤
          2 * ε * ((∑ r, ∑ s, e r s) / 2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨?_, fun ⟨r, _, _⟩ => isEmptyElim r, fun ε _ => ?_⟩
    · simp [softMultigraphClassical, softSimpleClassical]
    · simp [softMultigraphClassical, softSimpleClassical]
  · obtain ⟨h1, h2, h3⟩ := soft_fermionic_bosonic_of_nonempty hp h19
    exact ⟨h1, fun _ => h2, h3⟩

section Directed

variable (κin κout : K → ℝ)

/-- The right-hand side of Eq. (34). -/
noncomputable def softDirectedMultigraphClassical (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  ∑ r, ∑ s, e r s - ∑ k, (∑ r, n (r, k)) * κout k * log (κout k) -
    ∑ k, (∑ r, n (r, k)) * κin k * log (κin k) -
    ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * ∑ t, e t s)) +
    ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
        degreeMoment κout n r (l + 2) * degreeMoment κin n s (l + 2) / ((l + 1) * (l + 2))

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (34)** (`eq:dmdu`): at the directed classical limit (20), the directed multigraph
entropy equals the right-hand side of Eq. (34), when every argument is at most `1`. -/
theorem equation34 {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParamsDirected κin κout n e)
    (h : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κout k * κin k' ≤ rowSum e r * ∑ t, e t s) :
    softDirectedMultigraphEntropy n (classicalLimitDirected κin κout n e) =
      softDirectedMultigraphClassical κin κout n e := by
  obtain ⟨h13, hrow, hcol, -⟩ := equation20 κin κout hp
  have hR : ∀ r, 0 < rowSum e r := hp.out_pos'
  have hC : ∀ s, 0 < ∑ t, e t s := hp.in_pos'
  have hn_r : ∀ r, coarseSize n r ≠ 0 := fun r =>
    (soft_coarseSize_pos hp.size_nonneg (by rw [hp.out_consistent]; exact hR r)).ne'
  have hX : ∀ a b, classicalLimitDirected κin κout n e a b =
      n a * n b * (e a.1 b.1 / (rowSum e a.1 * ∑ t, e t b.1) * κout a.2 * κin b.2) := by
    intro a b; simp only [classicalLimitDirected]; ring
  have h1 : ∀ a b, 0 < n a → 0 < n b →
      e a.1 b.1 / (rowSum e a.1 * ∑ t, e t b.1) * κout a.2 * κin b.2 ≤ 1 := by
    intro a b ha hb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (mul_pos (hR _) (hC _))]
    exact h a.1 b.1 a.2 b.2 ha hb
  have key := sum_entropy_multi hp.size_nonneg
    (c := fun r s => e r s / (rowSum e r * ∑ t, e t s))
    (fun r s => div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hC s)).le)
    hp.out_pos hp.in_pos hX h1
  have hE : ∑ a, ∑ b, classicalLimitDirected κin κout n e a b = ∑ r, ∑ s, e r s := by
    simpa using soft_sum_block _ e (fun _ _ => (1 : ℝ)) h13
  have hL := soft_sum_block _ e (fun r s => log (e r s / (rowSum e r * ∑ t, e t s))) h13
  have hS : ∀ r s, ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
      (∑ k, n (r, k) * κout k ^ (l + 2)) * (∑ k, n (s, k) * κin k ^ (l + 2)) /
        ((l + 1) * (l + 2)) =
      coarseSize n r * coarseSize n s * ∑' l : ℕ, (-1) ^ l *
        (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
        degreeMoment κout n r (l + 2) * degreeMoment κin n s (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s => soft_tsum_moment (fun l => (-1) ^ l) κout κin n _ (hn_r r) (hn_r s)
  beta_reduce at key hL
  unfold softDirectedMultigraphEntropy softDirectedMultigraphClassical
  rw [key, hE, hL, soft_sum_log_row n κout _ hrow, soft_sum_log_col n κin _ hcol]
  simp only [hS]
  ring

end Directed

end Peixoto2012
