module

public import Peixoto2012.HardConstraints.Probabilities
public import Mathlib.Data.Nat.Choose.Cast

/-! # Sec. V B-C: the heuristic entropies of the hard ensembles

The paper's Eqs. (50), (53), (58) and (59) come from an assumption that it calls "not a rigorous
assumption": the numbers of edges between the vertex pairs, and of self-loops at the vertices,
are treated as independent, each with its law of Eq. (36) or (47), and the number `k'_i` of
half-edges of `i` towards block `s` as binomial with `k_i` trials and probability `e_rs / e_r`.
This file defines the value of that heuristic, from the leading terms (48)-(49) (resp. (52),
(56), (57)) averaged over the binomial `k'`, and proves that it equals the printed formula, up
to the vertex pairs `i = j` that the printed formula includes in its double sums. Nothing here
claims that the heuristic approximates the number of graphs.

`n_r` is the number of vertices of block `r`, `⟨k⟩_r = ∑_{i ∈ r} k_i / n_r`,
`⟨k²⟩_r = ∑_{i ∈ r} k_i² / n_r`, and `e_r = ∑_s e_rs`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- `C(j, 2)` as a real function of `j`. -/
noncomputable def choose2 (j : ℕ) : ℝ := (j.choose 2 : ℝ)

/-- `e_r = ∑_s e_rs` (for directed graphs, `e_r⁺`). -/
noncomputable def blockDegree (e : β → β → ℕ) (r : β) : ℝ := ∑ s, (e r s : ℝ)

/-- `⟨k⟩_r`, the mean degree of block `r`. -/
noncomputable def meanDegree (b : V → β) (k : V → ℕ) (r : β) : ℝ :=
  (∑ i with b i = r, (k i : ℝ)) / blockSize b r

/-- `⟨k²⟩_r`, the mean squared degree of block `r`. -/
noncomputable def meanSquareDegree (b : V → β) (k : V → ℕ) (r : β) : ℝ :=
  (∑ i with b i = r, (k i : ℝ) ^ 2) / blockSize b r

/-- The binomial mean of `C(K, 2)` is `C(k, 2) p² = k (k - 1) p² / 2`, from `⟨K (K - 1)⟩`. -/
private lemma heur_mean_choose2 (k : ℕ) (p : ℝ) :
    binomialMean choose2 k p = k * (k - 1) * p ^ 2 / 2 := by
  rw [← (binomial_k k p).2.1]
  unfold binomialMean choose2
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_choose_two]
  ring

omit [DecidableEq V] [Fintype β] in
/-- `n_r` is the number of vertices `i` with `b i = r`. -/
private lemma heur_blockSize (b : V → β) (r : β) : (blockSize b r : ℝ) = #{i | b i = r} := by
  unfold blockSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [DecidableEq V] [Fintype β] in
/-- `n_r (∑_{i ∈ r} f_i / n_r) = ∑_{i ∈ r} f_i`, also when block `r` is empty. -/
private lemma heur_size_mul (b : V → β) (r : β) (f : V → ℝ) :
    (blockSize b r : ℝ) * ((∑ i with b i = r, f i) / blockSize b r) = ∑ i with b i = r, f i := by
  rcases eq_or_ne (blockSize b r : ℝ) 0 with h | h
  · have hempty : ({i | b i = r} : Finset V) = ∅ := by
      rw [heur_blockSize] at h
      exact Finset.card_eq_zero.mp (by exact_mod_cast h)
    simp [hempty]
  · field_simp

omit [DecidableEq V] [Fintype β] in
/-- `⟨k²⟩_r - ⟨k⟩_r = ∑_{i ∈ r} k_i (k_i - 1) / n_r`. -/
private lemma heur_meanDiff (b : V → β) (k : V → ℕ) (r : β) :
    meanSquareDegree b k r - meanDegree b k r =
      (∑ i with b i = r, (k i : ℝ) * (k i - 1)) / blockSize b r := by
  unfold meanSquareDegree meanDegree
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq V] [Fintype β] in
/-- `(n_r X / Y) (∑_{i ∈ r} f_i / n_r) = (X / Y) ∑_{i ∈ r} f_i`. -/
private lemma heur_single_term (b : V → β) (r : β) (f : V → ℝ) (X Y : ℝ) :
    ((blockSize b r : ℝ) * X / Y) * ((∑ i with b i = r, f i) / blockSize b r) =
      X / Y * ∑ i with b i = r, f i := by
  calc _ = X / Y * ((blockSize b r : ℝ) * ((∑ i with b i = r, f i) / blockSize b r)) := by ring
    _ = _ := by rw [heur_size_mul]

omit [DecidableEq V] [Fintype β] in
/-- `(n_r n_s X / Y) (∑_{i ∈ r} f_i / n_r) (∑_{j ∈ s} g_j / n_s)
= (X / Y) (∑_{i ∈ r} f_i) (∑_{j ∈ s} g_j)`. -/
private lemma heur_pair_term (b : V → β) (r s : β) (f g : V → ℝ) (X Y : ℝ) :
    ((blockSize b r : ℝ) * blockSize b s * X / Y) * ((∑ i with b i = r, f i) / blockSize b r) *
        ((∑ j with b j = s, g j) / blockSize b s) =
      X / Y * (∑ i with b i = r, f i) * (∑ j with b j = s, g j) := by
  calc _ = X / Y * ((blockSize b r : ℝ) * ((∑ i with b i = r, f i) / blockSize b r)) *
        ((blockSize b s : ℝ) * ((∑ j with b j = s, g j) / blockSize b s)) := by ring
    _ = _ := by rw [heur_size_mul, heur_size_mul]

omit [DecidableEq V] in
/-- A sum over the vertices, grouped by blocks. -/
private lemma heur_sum_fiber (b : V → β) (F : β → V → ℝ) :
    ∑ i, F (b i) i = ∑ r, ∑ i with b i = r, F r i := by
  rw [← Finset.sum_fiberwise univ b (fun i => F (b i) i)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

omit [DecidableEq V] in
/-- `∑_i c_i h(b_i) = ∑_r h(r) ∑_{i ∈ r} c_i`. -/
private lemma heur_single_sum (b : V → β) (c : V → ℝ) (h : β → ℝ) :
    ∑ i, c i * h (b i) = ∑ r, h r * ∑ i with b i = r, c i := by
  rw [heur_sum_fiber b (fun r i => c i * h r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq V] in
/-- `∑_{i, j} c_i d_j g(b_i, b_j) = ∑_{r, s} g(r, s) (∑_{i ∈ r} c_i) (∑_{j ∈ s} d_j)`. -/
private lemma heur_double_sum (b : V → β) (c d : V → ℝ) (g : β → β → ℝ) :
    ∑ i, ∑ j, c i * d j * g (b i) (b j) =
      ∑ r, ∑ s, g r s * (∑ i with b i = r, c i) * (∑ j with b j = s, d j) := by
  have h1 : ∀ i, ∑ j, c i * d j * g (b i) (b j) =
      c i * ∑ s, g (b i) s * ∑ j with b j = s, d j := by
    intro i
    rw [Finset.mul_sum, heur_sum_fiber b (fun s j => c i * d j * g (b i) s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [heur_single_sum b c (fun r => ∑ s, g r s * ∑ j with b j = s, d j)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- `∑_{j ≠ i} F_j = ∑_j F_j - F_i`. -/
private lemma heur_sum_ne (F : V → ℝ) (i : V) : ∑ j with j ≠ i, F j = ∑ j, F j - F i := by
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ i)]

/-- The sum over the pairs `i ≠ j` is the sum over all the pairs minus the terms `i = j`:
`∑_{i ≠ j} c_i d_j g(b_i, b_j) = ∑_{r, s} g(r, s) C_r D_s - ∑_r g(r, r) ∑_{i ∈ r} c_i d_i`. -/
private lemma heur_offdiag (b : V → β) (c d : V → ℝ) (g : β → β → ℝ) :
    ∑ i, ∑ j with j ≠ i, c i * d j * g (b i) (b j) =
      ∑ r, ∑ s, g r s * (∑ i with b i = r, c i) * (∑ j with b j = s, d j) -
        ∑ r, g r r * ∑ i with b i = r, c i * d i := by
  simp only [heur_sum_ne, Finset.sum_sub_distrib, heur_double_sum]
  rw [← heur_single_sum b (fun i => c i * d i) (fun r => g r r)]

/-- The mean of a pair term: `(2/x²) ⟨C(K_i, 2)⟩ ⟨C(K_j, 2)⟩` with `p_i = x/A`, `p_j = x/D`. When
`x = 0` both sides vanish (`2/0 = 0`). -/
private lemma heur_pair_alg (x a A d D : ℝ) :
    2 / x ^ 2 * (a * (x / A) ^ 2 / 2) * (d * (x / D) ^ 2 / 2) =
      (1 / 2) * (a * d * (x ^ 2 / (A ^ 2 * D ^ 2))) := by
  have key : 2 / x ^ 2 * x ^ 2 * x ^ 2 = 2 * x ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  calc _ = (2 / x ^ 2 * x ^ 2 * x ^ 2) * a * d / (4 * A ^ 2 * D ^ 2) := by ring
    _ = _ := by rw [key]; ring

/-- The mean of a self-loop term: `(1/x) ⟨C(K_i, 2)⟩` with `p_i = x/A`. -/
private lemma heur_loop_alg (x a A : ℝ) :
    1 / x * (a * (x / A) ^ 2 / 2) = (1 / 2) * (a * (x / A ^ 2)) := by
  have key : 1 / x * x ^ 2 = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  calc _ = (1 / x * x ^ 2) * a / (2 * A ^ 2) := by ring
    _ = _ := by rw [key]; ring

/-- The mean of a directed self-loop term: `(1/x) ⟨K⁺_i⟩ ⟨K⁻_i⟩` with `p⁺ = x/A`, `p⁻ = x/D`. -/
private lemma heur_loop_alg_dir (x u A v D : ℝ) :
    1 / x * (u * (x / A)) * (v * (x / D)) = u * v * (x / (A * D)) := by
  have key : 1 / x * x ^ 2 = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  calc _ = (1 / x * x ^ 2) * u * v / (A * D) := by ring
    _ = _ := by rw [key]; ring

/-- `k (k - 1) ≥ 0` for a natural number `k`. -/
private lemma heur_c_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * (n - 1) := by
  rcases n with _ | n
  · simp
  · push_cast
    nlinarith

/-- `k (k - 1) = 0` exactly when `k ≤ 1`. -/
private lemma heur_c_eq_zero (n : ℕ) : (n : ℝ) * (n - 1) = 0 ↔ n ≤ 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · have : n = 0 := by exact_mod_cast h
      omega
    · have h1 : (n : ℝ) = 1 := by linarith
      have : n = 1 := by exact_mod_cast h1
      omega
  · intro h
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp

omit [DecidableEq V] in
/-- With one block, `n = |V|`, which is not `0` when the degrees sum to a positive number. -/
private lemma heur_blockSize_unit {k : V → ℕ} {m : ℕ} (hm : 0 < m) (hk : ∑ i, k i = m) :
    (blockSize (fun _ : V => ()) () : ℝ) ≠ 0 := by
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk
    omega
  rw [heur_blockSize]
  simp

/-- The heuristic value of `S_ghu` (simple graphs), from Eqs. (44)-(45), (48)-(49) and the
binomial `k'`: Eq. (40) plus, for each pair of vertices `i ∈ r`, `j ∈ s` (once per unordered pair)
the mean of `-(2/e_rs²) C(k'_i, 2) C(k'_j, 2)`, and for each vertex `i ∈ r` the mean of
`-(1/e_rr) C(k'_i, 2)`. -/
noncomputable def hardSimpleHeuristic (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e +
    (1 / 2) * ∑ i, ∑ j with j ≠ i,
      (-(2 / (e (b i) (b j) : ℝ) ^ 2)) *
        binomialMean choose2 (k i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (k j) (e (b j) (b i) / blockDegree e (b j)) +
    ∑ i, (-(1 / (e (b i) (b i) : ℝ))) *
      binomialMean choose2 (k i) (e (b i) (b i) / blockDegree e (b i))

/-- The right-hand side of Eq. (50). -/
noncomputable def equation50Formula (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e -
    (1 / 4) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * blockDegree e s ^ 2)) *
      (meanSquareDegree b k r - meanDegree b k r) * (meanSquareDegree b k s - meanDegree b k s) -
    (1 / 2) * ∑ r, (blockSize b r * (e r r : ℝ) / blockDegree e r ^ 2) *
      (meanSquareDegree b k r - meanDegree b k r)

/-- **Eq. (50)** (`eq:shdu`): the heuristic value is the right-hand side of Eq. (50), up to the
pairs `i = j` that Eq. (50) includes in its sum over the vertices of a block:
`heuristic = (50) + ∑_r (e_rr² / (4 e_r⁴)) ∑_{i ∈ r} (k_i (k_i - 1))²`. -/
theorem equation50 (b : V → β) (k : V → ℕ) (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) :
    hardSimpleHeuristic b k e =
      equation50Formula b k e +
        ∑ r, ((e r r : ℝ) ^ 2 / (4 * blockDegree e r ^ 4)) *
          ∑ i with b i = r, ((k i : ℝ) * (k i - 1)) ^ 2 := by
  have hP : ∀ i j, (-(2 / (e (b i) (b j) : ℝ) ^ 2)) *
        binomialMean choose2 (k i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (k j) (e (b j) (b i) / blockDegree e (b j)) =
      -(1 / 2) * ((k i : ℝ) * (k i - 1) * ((k j : ℝ) * (k j - 1)) *
        ((e (b i) (b j) : ℝ) ^ 2 / (blockDegree e (b i) ^ 2 * blockDegree e (b j) ^ 2))) := by
    intro i j
    rw [heur_mean_choose2, heur_mean_choose2, he (b j) (b i)]
    linear_combination (-1 : ℝ) * heur_pair_alg (e (b i) (b j) : ℝ) ((k i : ℝ) * (k i - 1))
      (blockDegree e (b i)) ((k j : ℝ) * (k j - 1)) (blockDegree e (b j))
  have hL : ∀ i, (-(1 / (e (b i) (b i) : ℝ))) *
        binomialMean choose2 (k i) (e (b i) (b i) / blockDegree e (b i)) =
      -(1 / 2) * ((k i : ℝ) * (k i - 1) * ((e (b i) (b i) : ℝ) / blockDegree e (b i) ^ 2)) := by
    intro i
    rw [heur_mean_choose2]
    linear_combination (-1 : ℝ) * heur_loop_alg (e (b i) (b i) : ℝ) ((k i : ℝ) * (k i - 1))
      (blockDegree e (b i))
  have hdiag : ∑ r, (e r r : ℝ) ^ 2 / (blockDegree e r ^ 2 * blockDegree e r ^ 2) *
        ∑ i with b i = r, (k i : ℝ) * (k i - 1) * ((k i : ℝ) * (k i - 1)) =
      4 * ∑ r, ((e r r : ℝ) ^ 2 / (4 * blockDegree e r ^ 4)) *
        ∑ i with b i = r, ((k i : ℝ) * (k i - 1)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (sq ((k i : ℝ) * (k i - 1))).symm]
    ring
  unfold hardSimpleHeuristic equation50Formula
  simp only [hP, hL, heur_meanDiff, heur_pair_term, heur_single_term, ← Finset.mul_sum]
  rw [heur_offdiag b (fun i => (k i : ℝ) * (k i - 1)) (fun i => (k i : ℝ) * (k i - 1))
      (fun r s => (e r s : ℝ) ^ 2 / (blockDegree e r ^ 2 * blockDegree e s ^ 2)),
    heur_single_sum b (fun i => (k i : ℝ) * (k i - 1))
      (fun r => (e r r : ℝ) / blockDegree e r ^ 2), hdiag]
  ring

omit [DecidableEq V] in
/-- With one block, Eq. (50) is `-E + E ln 2E - ∑_i ln k_i! - λ - λ²` with
`λ = ∑_i k_i (k_i - 1) / 4E` (`claim:bc1978`), the logarithm of the expression of the number of
graphs with a given degree sequence, `(2E - 1)!! / ∏_i k_i! · exp (-λ - λ²)`, with Stirling's
form of `ln (2E - 1)!!`. -/
theorem bc1978 (k : V → ℕ) (E : ℕ) (hE : 0 < E) (hk : ∑ i, k i = 2 * E) :
    equation50Formula (fun _ => ()) k (fun _ _ => 2 * E) =
      -(E : ℝ) + E * log (2 * E) - ∑ i, log ((k i).factorial) -
        (∑ i, (k i : ℝ) * (k i - 1)) / (4 * E) - ((∑ i, (k i : ℝ) * (k i - 1)) / (4 * E)) ^ 2 := by
  have hE' : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hn := heur_blockSize_unit (Nat.mul_pos two_pos hE) hk
  have hlog : log ((E : ℝ)⁻¹ * 2⁻¹) = -log (2 * E) := by
    rw [← mul_inv, Real.log_inv, mul_comm]
  unfold equation50Formula configurationEntropyFormula
  simp [heur_meanDiff, blockDegree, hlog]
  field_simp
  ring

/-- The expression of Bianconi agrees with that of Bender and Canfield up to a constant
(`claim:bianconi`, Sec. V B): with `λ = (⟨k²⟩ - ⟨k⟩) / (2 ⟨k⟩)`,
`-λ - λ² = -(1/4) (⟨k²⟩ / ⟨k⟩)² + 1/4`. -/
theorem bianconi_constant {m1 m2 : ℝ} (h : m1 ≠ 0) :
    -((m2 - m1) / (2 * m1)) - ((m2 - m1) / (2 * m1)) ^ 2 = -(1 / 4) * (m2 / m1) ^ 2 + 1 / 4 := by
  field_simp
  ring

omit [DecidableEq V] in
/-- The sanity check of Sec. V B (`claim:sanity`): `⟨k²⟩_r = ⟨k⟩_r` exactly when every degree of
block `r` is `0` or `1` (`k_i = 1` for vertices with edges), and then Eq. (50) is Eq. (40). -/
theorem sanity (b : V → β) (k : V → ℕ) (e : β → β → ℕ) :
    (∀ r, 0 < blockSize b r →
      (meanSquareDegree b k r = meanDegree b k r ↔ ∀ i, b i = r → k i ≤ 1)) ∧
    ((∀ i, k i ≤ 1) → equation50Formula b k e = configurationEntropyFormula k e) := by
  refine ⟨fun r hr => ?_, fun h => ?_⟩
  · have hn : (blockSize b r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← sub_eq_zero, heur_meanDiff, div_eq_zero_iff, or_iff_left hn,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => heur_c_nonneg (k i)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heur_c_eq_zero]
  · have hS : ∀ r, meanSquareDegree b k r - meanDegree b k r = 0 := fun r => by
      rw [heur_meanDiff, Finset.sum_eq_zero fun i _ => (heur_c_eq_zero (k i)).mpr (h i),
        zero_div]
    simp [equation50Formula, hS]

/-- The heuristic value of `S_mhu` (multigraphs), from Eqs. (54)-(57): Eq. (40) plus the means of
`(2/e_rs²) C(k'_i, 2) C(k'_j, 2)` over the vertex pairs and of `(1/e_rr) C(k'_i, 2)` over the
vertices. -/
noncomputable def hardMultigraphHeuristic (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e +
    (1 / 2) * ∑ i, ∑ j with j ≠ i,
      (2 / (e (b i) (b j) : ℝ) ^ 2) *
        binomialMean choose2 (k i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (k j) (e (b j) (b i) / blockDegree e (b j)) +
    ∑ i, (1 / (e (b i) (b i) : ℝ)) *
      binomialMean choose2 (k i) (e (b i) (b i) / blockDegree e (b i))

/-- The right-hand side of Eq. (58): Eq. (50) with the signs of its last two terms changed. -/
noncomputable def equation58Formula (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e +
    (1 / 4) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * blockDegree e s ^ 2)) *
      (meanSquareDegree b k r - meanDegree b k r) * (meanSquareDegree b k s - meanDegree b k s) +
    (1 / 2) * ∑ r, (blockSize b r * (e r r : ℝ) / blockDegree e r ^ 2) *
      (meanSquareDegree b k r - meanDegree b k r)

/-- **Eq. (58)** (`eq:mhdu`): the heuristic value for multigraphs is the right-hand side of
Eq. (58), up to the pairs `i = j`:
`heuristic = (58) - ∑_r (e_rr² / (4 e_r⁴)) ∑_{i ∈ r} (k_i (k_i - 1))²`. -/
theorem equation58 (b : V → β) (k : V → ℕ) (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) :
    hardMultigraphHeuristic b k e =
      equation58Formula b k e -
        ∑ r, ((e r r : ℝ) ^ 2 / (4 * blockDegree e r ^ 4)) *
          ∑ i with b i = r, ((k i : ℝ) * (k i - 1)) ^ 2 := by
  have hP : ∀ i j, (2 / (e (b i) (b j) : ℝ) ^ 2) *
        binomialMean choose2 (k i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (k j) (e (b j) (b i) / blockDegree e (b j)) =
      (1 / 2) * ((k i : ℝ) * (k i - 1) * ((k j : ℝ) * (k j - 1)) *
        ((e (b i) (b j) : ℝ) ^ 2 / (blockDegree e (b i) ^ 2 * blockDegree e (b j) ^ 2))) := by
    intro i j
    rw [heur_mean_choose2, heur_mean_choose2, he (b j) (b i)]
    exact heur_pair_alg (e (b i) (b j) : ℝ) ((k i : ℝ) * (k i - 1))
      (blockDegree e (b i)) ((k j : ℝ) * (k j - 1)) (blockDegree e (b j))
  have hL : ∀ i, (1 / (e (b i) (b i) : ℝ)) *
        binomialMean choose2 (k i) (e (b i) (b i) / blockDegree e (b i)) =
      (1 / 2) * ((k i : ℝ) * (k i - 1) * ((e (b i) (b i) : ℝ) / blockDegree e (b i) ^ 2)) := by
    intro i
    rw [heur_mean_choose2]
    exact heur_loop_alg (e (b i) (b i) : ℝ) ((k i : ℝ) * (k i - 1)) (blockDegree e (b i))
  have hdiag : ∑ r, (e r r : ℝ) ^ 2 / (blockDegree e r ^ 2 * blockDegree e r ^ 2) *
        ∑ i with b i = r, (k i : ℝ) * (k i - 1) * ((k i : ℝ) * (k i - 1)) =
      4 * ∑ r, ((e r r : ℝ) ^ 2 / (4 * blockDegree e r ^ 4)) *
        ∑ i with b i = r, ((k i : ℝ) * (k i - 1)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (sq ((k i : ℝ) * (k i - 1))).symm]
    ring
  unfold hardMultigraphHeuristic equation58Formula
  simp only [hP, hL, heur_meanDiff, heur_pair_term, heur_single_term, ← Finset.mul_sum]
  rw [heur_offdiag b (fun i => (k i : ℝ) * (k i - 1)) (fun i => (k i : ℝ) * (k i - 1))
      (fun r s => (e r s : ℝ) ^ 2 / (blockDegree e r ^ 2 * blockDegree e s ^ 2)),
    heur_single_sum b (fun i => (k i : ℝ) * (k i - 1))
      (fun r => (e r r : ℝ) / blockDegree e r ^ 2), hdiag]
  ring

omit [DecidableEq V] in
/-- With one block, Eq. (58) is `-E + E ln 2E - ∑_i ln k_i! + λ + λ²` (`claim:wormald1981`). -/
theorem wormald1981 (k : V → ℕ) (E : ℕ) (hE : 0 < E) (hk : ∑ i, k i = 2 * E) :
    equation58Formula (fun _ => ()) k (fun _ _ => 2 * E) =
      -(E : ℝ) + E * log (2 * E) - ∑ i, log ((k i).factorial) +
        (∑ i, (k i : ℝ) * (k i - 1)) / (4 * E) + ((∑ i, (k i : ℝ) * (k i - 1)) / (4 * E)) ^ 2 := by
  have hE' : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hn := heur_blockSize_unit (Nat.mul_pos two_pos hE) hk
  have hlog : log ((E : ℝ)⁻¹ * 2⁻¹) = -log (2 * E) := by
    rw [← mul_inv, Real.log_inv, mul_comm]
  unfold equation58Formula configurationEntropyFormula
  simp [heur_meanDiff, blockDegree, hlog]
  field_simp
  ring

section Directed

variable (b : V → β) (kout kin : V → ℕ) (e : β → β → ℕ)

/-- `e_s⁻ = ∑_r e_rs`. -/
noncomputable def inBlockDegree (s : β) : ℝ := ∑ r, (e r s : ℝ)

/-- The heuristic value of `S_ghu` for directed simple graphs (Sec. V B 1): Eq. (43) plus, for each
ordered pair `i ≠ j`, the mean of `-(2/e_rs²) C(k'⁺_i, 2) C(k'⁻_j, 2)`, and for each vertex the
mean of `-k'⁺_i k'⁻_i / e_rr` (Eq. (52)), the binomial `k'⁺_i` and `k'⁻_i` being independent. -/
noncomputable def hardDirectedHeuristic : ℝ :=
  directedConfigurationEntropyFormula kout kin e +
    ∑ i, ∑ j with j ≠ i,
      (-(2 / (e (b i) (b j) : ℝ) ^ 2)) *
        binomialMean choose2 (kout i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (kin j) (e (b i) (b j) / inBlockDegree e (b j)) +
    ∑ i, (-(1 / (e (b i) (b i) : ℝ))) *
      binomialMean (fun x => x) (kout i) (e (b i) (b i) / blockDegree e (b i)) *
      binomialMean (fun x => x) (kin i) (e (b i) (b i) / inBlockDegree e (b i))

/-- The right-hand side of Eq. (53). -/
noncomputable def equation53Formula : ℝ :=
  directedConfigurationEntropyFormula kout kin e -
    (1 / 2) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * inBlockDegree e s ^ 2)) *
      (meanSquareDegree b kout r - meanDegree b kout r) *
      (meanSquareDegree b kin s - meanDegree b kin s) -
    ∑ r, (blockSize b r * (e r r : ℝ) / (blockDegree e r * inBlockDegree e r)) *
      ((∑ i with b i = r, (kout i : ℝ) * kin i) / blockSize b r)

/-- **Eq. (53)** (`eq:shdu_dir`): the directed heuristic value is the right-hand side of
Eq. (53), up to the pairs `i = j` that the printed double sum includes. -/
theorem equation53 :
    hardDirectedHeuristic b kout kin e =
      equation53Formula b kout kin e +
        ∑ r, ((e r r : ℝ) ^ 2 / (2 * blockDegree e r ^ 2 * inBlockDegree e r ^ 2)) *
          ∑ i with b i = r, ((kout i : ℝ) * (kout i - 1)) * ((kin i : ℝ) * (kin i - 1)) := by
  have hP : ∀ i j, (-(2 / (e (b i) (b j) : ℝ) ^ 2)) *
        binomialMean choose2 (kout i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (kin j) (e (b i) (b j) / inBlockDegree e (b j)) =
      -(1 / 2) * ((kout i : ℝ) * (kout i - 1) * ((kin j : ℝ) * (kin j - 1)) *
        ((e (b i) (b j) : ℝ) ^ 2 / (blockDegree e (b i) ^ 2 * inBlockDegree e (b j) ^ 2))) := by
    intro i j
    rw [heur_mean_choose2, heur_mean_choose2]
    linear_combination (-1 : ℝ) * heur_pair_alg (e (b i) (b j) : ℝ) ((kout i : ℝ) * (kout i - 1))
      (blockDegree e (b i)) ((kin j : ℝ) * (kin j - 1)) (inBlockDegree e (b j))
  have hL : ∀ i, (-(1 / (e (b i) (b i) : ℝ))) *
        binomialMean (fun x => x) (kout i) (e (b i) (b i) / blockDegree e (b i)) *
        binomialMean (fun x => x) (kin i) (e (b i) (b i) / inBlockDegree e (b i)) =
      -((kout i : ℝ) * kin i * ((e (b i) (b i) : ℝ) / (blockDegree e (b i) * inBlockDegree e (b i)))) := by
    intro i
    rw [(binomial_k _ _).1, (binomial_k _ _).1]
    linear_combination (-1 : ℝ) * heur_loop_alg_dir (e (b i) (b i) : ℝ) (kout i : ℝ)
      (blockDegree e (b i)) (kin i : ℝ) (inBlockDegree e (b i))
  have hdiag : ∑ r, (e r r : ℝ) ^ 2 / (blockDegree e r ^ 2 * inBlockDegree e r ^ 2) *
        ∑ i with b i = r, (kout i : ℝ) * (kout i - 1) * ((kin i : ℝ) * (kin i - 1)) =
      2 * ∑ r, ((e r r : ℝ) ^ 2 / (2 * blockDegree e r ^ 2 * inBlockDegree e r ^ 2)) *
        ∑ i with b i = r, ((kout i : ℝ) * (kout i - 1)) * ((kin i : ℝ) * (kin i - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  unfold hardDirectedHeuristic equation53Formula
  simp only [hP, hL, heur_meanDiff, heur_pair_term, heur_single_term, ← Finset.mul_sum,
    Finset.sum_neg_distrib]
  rw [heur_offdiag b (fun i => (kout i : ℝ) * (kout i - 1)) (fun i => (kin i : ℝ) * (kin i - 1))
      (fun r s => (e r s : ℝ) ^ 2 / (blockDegree e r ^ 2 * inBlockDegree e s ^ 2)),
    heur_single_sum b (fun i => (kout i : ℝ) * kin i)
      (fun r => (e r r : ℝ) / (blockDegree e r * inBlockDegree e r)), hdiag]
  ring

/-- The heuristic value for directed multigraphs (Sec. V C 1): Eq. (43) plus, for each ordered
pair `(i, j)`, `i = j` included (self-loops are parallel edges like the others), the mean of
`(2/e_rs²) C(k'⁺_i, 2) C(k'⁻_j, 2)`. -/
noncomputable def hardDirectedMultigraphHeuristic : ℝ :=
  directedConfigurationEntropyFormula kout kin e +
    ∑ i, ∑ j, (2 / (e (b i) (b j) : ℝ) ^ 2) *
        binomialMean choose2 (kout i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (kin j) (e (b i) (b j) / inBlockDegree e (b j))

/-- The right-hand side of Eq. (59). -/
noncomputable def equation59Formula : ℝ :=
  directedConfigurationEntropyFormula kout kin e +
    (1 / 2) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * inBlockDegree e s ^ 2)) *
      (meanSquareDegree b kout r - meanDegree b kout r) *
      (meanSquareDegree b kin s - meanDegree b kin s)

omit [DecidableEq V] in
/-- **Eq. (59)** (`eq:mhdu_dir`): the heuristic value for directed multigraphs is exactly the
right-hand side of Eq. (59). -/
theorem equation59 : hardDirectedMultigraphHeuristic b kout kin e = equation59Formula b kout kin e := by
  have hP : ∀ i j, (2 / (e (b i) (b j) : ℝ) ^ 2) *
        binomialMean choose2 (kout i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (kin j) (e (b i) (b j) / inBlockDegree e (b j)) =
      (1 / 2) * ((kout i : ℝ) * (kout i - 1) * ((kin j : ℝ) * (kin j - 1)) *
        ((e (b i) (b j) : ℝ) ^ 2 / (blockDegree e (b i) ^ 2 * inBlockDegree e (b j) ^ 2))) := by
    intro i j
    rw [heur_mean_choose2, heur_mean_choose2]
    exact heur_pair_alg (e (b i) (b j) : ℝ) ((kout i : ℝ) * (kout i - 1))
      (blockDegree e (b i)) ((kin j : ℝ) * (kin j - 1)) (inBlockDegree e (b j))
  unfold hardDirectedMultigraphHeuristic equation59Formula
  simp only [hP, heur_meanDiff, heur_pair_term, ← Finset.mul_sum]
  rw [heur_double_sum b (fun i => (kout i : ℝ) * (kout i - 1)) (fun i => (kin i : ℝ) * (kin i - 1))
      (fun r s => (e r s : ℝ) ^ 2 / (blockDegree e r ^ 2 * inBlockDegree e s ^ 2))]

omit [DecidableEq V] in
/-- With one block, Eq. (53) is
`-E + E ln E - ∑ ln k⁺! - ∑ ln k⁻! - (∑ k⁺(k⁺ - 1))(∑ k⁻(k⁻ - 1)) / (2E²) - ∑ k⁺ k⁻ / E`
(`claim:bc1978_dir`). -/
theorem bc1978_directed (kout kin : V → ℕ) (E : ℕ) (hE : 0 < E) (hout : ∑ i, kout i = E)
    :
    equation53Formula (fun _ => ()) kout kin (fun _ _ => E) =
      -(E : ℝ) + E * log E - ∑ i, log ((kout i).factorial) - ∑ i, log ((kin i).factorial) -
        (∑ i, (kout i : ℝ) * (kout i - 1)) * (∑ i, (kin i : ℝ) * (kin i - 1)) / (2 * (E : ℝ) ^ 2) -
        (∑ i, (kout i : ℝ) * kin i) / E := by
  have hE' : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hn := heur_blockSize_unit hE hout
  unfold equation53Formula directedConfigurationEntropyFormula
  simp [heur_meanDiff, blockDegree, inBlockDegree]
  field_simp
  ring

omit [DecidableEq V] in
/-- With one block, Eq. (59) is
`-E + E ln E - ∑ ln k⁺! - ∑ ln k⁻! + (∑ k⁺(k⁺ - 1))(∑ k⁻(k⁻ - 1)) / (2E²)`
(`claim:bc1974`), the logarithm of the expression of the number of nonnegative integer matrices
with given row and column sums, with Stirling's form of `ln E!`. -/
theorem bc1974 (kout kin : V → ℕ) (E : ℕ) (hE : 0 < E) (hout : ∑ i, kout i = E)
    :
    equation59Formula (fun _ => ()) kout kin (fun _ _ => E) =
      -(E : ℝ) + E * log E - ∑ i, log ((kout i).factorial) - ∑ i, log ((kin i).factorial) +
        (∑ i, (kout i : ℝ) * (kout i - 1)) * (∑ i, (kin i : ℝ) * (kin i - 1)) / (2 * (E : ℝ) ^ 2) := by
  have hE' : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hn := heur_blockSize_unit hE hout
  unfold equation59Formula directedConfigurationEntropyFormula
  simp [heur_meanDiff, blockDegree, inBlockDegree]
  field_simp
  ring

end Directed

end Peixoto2012
