module

public import Peixoto2012.SimpleGraphs.Count
public import NetworkScience.Count.Multigraphs
public import Mathlib.Data.Nat.Choose.Cast

/-! # Sec. IV: the number of multigraphs with given block counts

Eqs. (22)-(23) and (27), the counts of multigraphs and of directed multigraphs (parallel edges
and self-loops allowed, a self-loop adding `2` to the diagonal of an undirected multigraph), and
the comparison with the multigraphs without repeated edges.

A multigraph is the multiset of its edges, an edge being an unordered pair of vertices (a
self-loop is a pair `{i, i}`). It has block counts `e` exactly when the multiset has `e_rs` edges
in the class `s(r, s)` of unordered pairs of blocks for `r ≠ s` and `e_rr / 2` in the class
`s(r, r)`. As for simple graphs, the edges of the different classes are chosen independently, now
with repetition (`Finset.natCard_multiset_filter_card_fiber_eq`), which gives the factors
`Ω_rs` of Eq. (22). A directed multigraph is a multiset of ordered pairs. A multigraph without
repeated edges is a set of unordered pairs (`Finset.card_powerset_filter_card_fiber_eq`); in a
class with `N` places and `k` edges the fraction of the multisets without repetition is
`C(N, k) / ((N, k)) = ∏_{j < k} (N - j) / (N + j)`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- The unordered pairs `{i, j}` (self-pairs included) with `i` in block `r` and `j` in block `s`:
the places for an edge between `r` and `s` in a multigraph. -/
noncomputable def multiBlockPairs [Fintype V] (b : V → β) (r s : β) : Finset (Sym2 V) := by
  classical exact {z | ∃ i j, z = s(i, j) ∧ b i = r ∧ b j = s}

/-- The number of `m`-combinations with repetition from a set of size `N` is
`((N, m)) = C(N + m - 1, m)` (`claim:multichoose`, Sec. IV). -/
theorem multichoose_card (α : Type*) [Fintype α] (m : ℕ) :
    Nat.card (Sym α m) = Nat.multichoose (Fintype.card α) m ∧
      Nat.multichoose (Fintype.card α) m = (Fintype.card α + m - 1).choose m := by
  classical
  exact ⟨by rw [Nat.card_eq_fintype_card]; exact Sym.card_sym_eq_multichoose α m,
    Nat.multichoose_eq _ _⟩

/-- The multisets of `m` elements of a finite set `S`, repetitions allowed, are the
`m`-combinations with repetition from `S`: there are `((|S|, m))` of them. -/
theorem count_natCard_multiset_mem {α : Type*} (S : Finset α) (m : ℕ) :
    Nat.card {M : Multiset α // (∀ z ∈ M, z ∈ S) ∧ M.card = m} = Nat.multichoose #S m := by
  rw [← Fintype.card_coe S, ← (multichoose_card S m).1]
  symm
  refine Nat.card_eq_of_bijective
    (fun x : Sym S m => ⟨(x : Multiset S).map Subtype.val, fun z hz => ?_, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hz
    exact a.2
  · rw [Multiset.card_map]
    exact x.2
  · intro x y hxy
    exact Sym.ext (Multiset.map_injective Subtype.val_injective (congrArg Subtype.val hxy))
  · rintro ⟨M, hM, hcard⟩
    lift M to Multiset S using hM
    exact ⟨⟨M, by rwa [Multiset.card_map] at hcard⟩, rfl⟩

/-! ### Analytic bounds in one class

In a class with `N` places and `k` edges, `C(N, k) = N↓k / k!` and `((N, k)) = N↑k / k!`, with
the falling factorial `N↓k = N (N - 1) ⋯ (N - k + 1)` and the rising factorial
`N↑k = N (N + 1) ⋯ (N + k - 1)`. -/

/-- `(N - k (k - 1)) N↑k ≤ N N↓k`: the ratio `N↓k / N↑k = ∏_{j < k} (N - j) / (N + j)` is at least
`1 - k (k - 1) / N`. -/
theorem count_ascFactorial_le (N : ℕ) : ∀ k : ℕ,
    ((N : ℝ) - k * (k - 1)) * N.ascFactorial k ≤ N * N.descFactorial k
  | 0 => by simp
  | k + 1 => by
    have ih := count_ascFactorial_le N k
    have hA : (0 : ℝ) ≤ N.ascFactorial k := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [Nat.ascFactorial_succ, Nat.descFactorial_succ]
    by_cases hk : k ≤ N
    · have hNk : (0 : ℝ) ≤ N - k := by
        rw [sub_nonneg]
        exact_mod_cast hk
      push_cast [Nat.cast_sub hk]
      nlinarith [mul_le_mul_of_nonneg_left ih hNk, mul_nonneg (pow_nonneg hk0 3) hA]
    · replace hk := not_le.1 hk
      rw [Nat.sub_eq_zero_of_le hk.le]
      have hkN : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have h1 : (N : ℝ) - (k + 1) * k ≤ 0 := by nlinarith
      have h2 : (0 : ℝ) ≤ (N + k) * N.ascFactorial k := mul_nonneg (by linarith) hA
      push_cast
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]

/-- For `2k ≤ N`: `N↓k > 0` and `ln N↑k - ln N↓k ≤ 2 k (k - 1) / N`, from
`ln ((N + j) / (N - j)) ≤ 2j / (N - j) ≤ 4j / N` for `j < k`. -/
theorem count_log_ascFactorial_sub_le {N : ℕ} (hN : 0 < N) : ∀ k : ℕ, 2 * k ≤ N →
    0 < N.descFactorial k ∧
      log (N.ascFactorial k) - log (N.descFactorial k) ≤ 2 * k * ((k : ℝ) - 1) / N
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨hD, ih⟩ := count_log_ascFactorial_sub_le hN k (by omega)
    have hkN : k < N := by omega
    have hA : 0 < N.ascFactorial k := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      exact Nat.ascFactorial_pos n k
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hNk : (0 : ℝ) < N - k := by
      have : (k : ℝ) < N := by exact_mod_cast hkN
      linarith
    have hk2 : 2 * (k : ℝ) + 2 ≤ N := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Nat.ascFactorial_succ, Nat.descFactorial_succ]
    refine ⟨Nat.mul_pos (by omega) hD, ?_⟩
    have hAr : (0 : ℝ) < N.ascFactorial k := by exact_mod_cast hA
    have hDr : (0 : ℝ) < N.descFactorial k := by exact_mod_cast hD
    push_cast [Nat.cast_sub hkN.le]
    rw [log_mul (by positivity) hAr.ne', log_mul hNk.ne' hDr.ne']
    have hlog : log (N + k) - log (N - k) ≤ 2 * k / (N - k) := by
      rw [← log_div (by positivity) hNk.ne']
      have hpos : (0 : ℝ) < (N + k) / (N - k) := by positivity
      calc log ((N + k) / (N - k)) ≤ (N + k) / (N - k) - 1 := log_le_sub_one_of_pos hpos
        _ = 2 * k / (N - k) := by field_simp; ring
    have hfrac : 2 * (k : ℝ) / (N - k) ≤ 4 * k / N := by
      rw [div_le_div_iff₀ hNk hNr]
      nlinarith
    have hsum : 2 * k * ((k : ℝ) - 1) / N + 4 * k / N =
        2 * ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / N := by
      field_simp
      ring
    linarith

/-- In a class with `N` places and `k` edges (`k = 0` when `N = 0`), the edges can be placed with
repetition in `((N, k)) > 0` ways, at least as many as the `C(N, k)` ways without repetition. -/
theorem count_choose_le_multichoose (N k : ℕ) (h : N = 0 → k = 0) :
    0 < N.multichoose k ∧ N.choose k ≤ N.multichoose k := by
  rw [Nat.multichoose_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [h rfl]
    simp
  · refine ⟨Nat.choose_pos (by omega), ?_⟩
    rcases k with _ | k
    · simp
    · exact Nat.choose_le_choose _ (by omega)

/-- In a class with `N` places and `k` edges, the fraction `C(N, k) / ((N, k))` of the placements
without repetition is at least `1 - k² / N`. -/
theorem count_choose_div_multichoose_ge (N k : ℕ) (h : N = 0 → k = 0) :
    1 - (k : ℝ) ^ 2 / N ≤ (N.choose k : ℝ) / N.multichoose k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [h rfl]
    simp
  · have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hdesc : (N.descFactorial k : ℝ) = k.factorial * N.choose k := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N k
    have hasc : (N.ascFactorial k : ℝ) = k.factorial * N.multichoose k := by
      rw [Nat.multichoose_eq]
      exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' N k
    have hM : (0 : ℝ) < N.multichoose k := by
      exact_mod_cast (count_choose_le_multichoose N k h).1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have key := count_ascFactorial_le N k
    rw [hdesc, hasc] at key
    have h1 : ((N : ℝ) - k * (k - 1)) * N.multichoose k ≤ N * N.choose k := by
      refine le_of_mul_le_mul_left ?_ hfac
      linarith
    rw [le_div_iff₀ hM]
    have h2 : (1 - (k : ℝ) ^ 2 / N) * N.multichoose k =
        ((N : ℝ) - k ^ 2) * N.multichoose k / N := by
      field_simp
    rw [h2, div_le_iff₀ hNr]
    nlinarith [mul_nonneg hk0 hM.le]

/-- In a class with `N` places and `k ≤ N / 2` edges,
`ln ((N, k)) - ln C(N, k) ≤ 2 k² / N`, both counts being positive. -/
theorem count_log_multichoose_sub_le (N k : ℕ) (h : 2 * k ≤ N) :
    0 < N.choose k ∧ 0 < N.multichoose k ∧
      log (N.multichoose k) - log (N.choose k) ≤ 2 * (k : ℝ) ^ 2 / N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := by omega
    simp
  · obtain ⟨-, hlog⟩ := count_log_ascFactorial_sub_le hN k h
    have hC : 0 < N.choose k := Nat.choose_pos (by omega)
    have hM : 0 < N.multichoose k := (count_choose_le_multichoose N k (by omega)).1
    refine ⟨hC, hM, ?_⟩
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hdesc : (N.descFactorial k : ℝ) = k.factorial * N.choose k := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N k
    have hasc : (N.ascFactorial k : ℝ) = k.factorial * N.multichoose k := by
      rw [Nat.multichoose_eq]
      exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' N k
    have hCr : (0 : ℝ) < N.choose k := by exact_mod_cast hC
    have hMr : (0 : ℝ) < N.multichoose k := by exact_mod_cast hM
    rw [hdesc, hasc, log_mul hfac.ne' hMr.ne', log_mul hfac.ne' hCr.ne'] at hlog
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle : 2 * k * ((k : ℝ) - 1) / N ≤ 2 * (k : ℝ) ^ 2 / N :=
      div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
    linarith

/-- `∏_i ρ_i ≥ 1 - ∑_i t_i` for `0 ≤ ρ_i ≤ 1` and `ρ_i ≥ 1 - t_i`. -/
theorem count_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (ρ t : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ ρ i) (h1 : ∀ i ∈ s, ρ i ≤ 1) (ht : ∀ i ∈ s, 1 - t i ≤ ρ i) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, ρ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h0' : ∀ i ∈ s, 0 ≤ ρ i := fun i hi => h0 i (mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, ρ i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, ρ i ≤ 1 := prod_le_one₀ h0' h1'
    have ih' := ih h0' h1' fun i hi => ht i (mem_insert_of_mem hi)
    have ha1 := h1 a (mem_insert_self a s)
    have hat := ht a (mem_insert_self a s)
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hP1)]

/-- Over classes with `N_x` places and `k_x` edges (`k_x = 0` when `N_x = 0`), the fraction of
the placements without repetition, `∏_x C(N_x, k_x) / ∏_x ((N_x, k_x))`, is at least
`1 - ∑_x k_x² / N_x`. -/
theorem count_prod_choose_div_ge {ι : Type*} [Fintype ι] (N k : ι → ℕ)
    (h : ∀ x, N x = 0 → k x = 0) :
    1 - ∑ x, (k x : ℝ) ^ 2 / N x ≤
      ((∏ x, (N x).choose (k x) : ℕ) : ℝ) / ((∏ x, (N x).multichoose (k x) : ℕ) : ℝ) := by
  push_cast
  rw [← prod_div_distrib]
  refine count_one_sub_sum_le_prod univ _ _ (fun x _ => by positivity) (fun x _ => ?_)
    (fun x _ => count_choose_div_multichoose_ge (N x) (k x) (h x))
  have hM : (0 : ℝ) < (N x).multichoose (k x) := by
    exact_mod_cast (count_choose_le_multichoose (N x) (k x) (h x)).1
  rw [div_le_one hM]
  exact_mod_cast (count_choose_le_multichoose (N x) (k x) (h x)).2

/-- Over classes with `N_x` places and `k_x ≤ N_x / 2` edges,
`ln ∏_x ((N_x, k_x)) - ∑_x 2 k_x² / N_x ≤ ln ∏_x C(N_x, k_x)`. -/
theorem count_log_prod_le {ι : Type*} [Fintype ι] (N k : ι → ℕ) (h : ∀ x, 2 * k x ≤ N x) :
    log ((∏ x, (N x).multichoose (k x) : ℕ) : ℝ) - ∑ x, 2 * (k x : ℝ) ^ 2 / N x ≤
      log ((∏ x, (N x).choose (k x) : ℕ) : ℝ) := by
  push_cast
  rw [log_prod (fun x _ => ?_), log_prod (fun x _ => ?_)]
  · have hle : ∑ x, (log ((N x).multichoose (k x)) - log ((N x).choose (k x))) ≤
        ∑ x, 2 * (k x : ℝ) ^ 2 / N x :=
      sum_le_sum fun x _ => (count_log_multichoose_sub_le (N x) (k x) (h x)).2.2
    rw [sum_sub_distrib] at hle
    linarith
  · exact_mod_cast (count_log_multichoose_sub_le (N x) (k x) (h x)).1.ne'
  · exact_mod_cast (count_log_multichoose_sub_le (N x) (k x) (h x)).2.1.ne'

section Count

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq V] [Fintype β] [DecidableEq β] in
/-- The unordered pairs of the class `s(r, s)` are the places `multiBlockPairs b r s` for an edge
between `r` and `s`. -/
theorem count_mem_multiBlockPairs (b : V → β) (r s : β) (z : Sym2 V) :
    z ∈ multiBlockPairs b r s ↔ Sym2.map b z = s(r, s) := by
  classical
  simp only [multiBlockPairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, j, rfl, hi, hj⟩
    rw [Sym2.map_mk, hi, hj]
  · intro hm
    induction z with
    | _ i j =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, j, rfl, h1, h2⟩
      · exact ⟨j, i, Sym2.eq_swap, h2, h1⟩

omit [DecidableEq V] [Fintype β] in
theorem count_filter_eq_multiBlockPairs (b : V → β) (r s : β) :
    ({z | Sym2.map b z = s(r, s)} : Finset (Sym2 V)) = multiBlockPairs b r s := by
  ext z
  rw [count_mem_multiBlockPairs]
  simp

omit [Fintype β] in
/-- Between two blocks `r ≠ s` there are `n_r n_s` places for an edge. -/
theorem count_card_multiBlockPairs (b : V → β) {r s : β} (hrs : r ≠ s) :
    #(multiBlockPairs b r s) = blockSize b r * blockSize b s := by
  simp only [blockSize_eq_networkScience]
  rw [← count_filter_eq_multiBlockPairs, NetworkScience.card_sym2_map_eq_of_ne b hrs]

omit [DecidableEq V] [Fintype β] in
/-- Inside block `r` there are `((n_r, 2)) = n_r (n_r + 1) / 2` places for an edge, the `n_r`
self-loops included. -/
theorem count_card_multiBlockPairs_diag (b : V → β) (r : β) :
    #(multiBlockPairs b r r) = Nat.multichoose (blockSize b r) 2 := by
  rw [blockSize_eq_networkScience, ← count_filter_eq_multiBlockPairs,
    NetworkScience.card_sym2_map_eq_self]

set_option linter.unusedSectionVars false in
/-- **Eq. (22)** (`eq:multi_edges`), between two blocks: `m` edges between blocks `r ≠ s` of a
multigraph can be placed in `Ω_rs = ((n_r n_s, m))` ways. -/
theorem equation22 (b : V → β) {r s : β} (hrs : r ≠ s) (m : ℕ) :
    Nat.card {M : Multiset (Sym2 V) // (∀ z ∈ M, z ∈ multiBlockPairs b r s) ∧ M.card = m} =
      Nat.multichoose (blockSize b r * blockSize b s) m := by
  rw [count_natCard_multiset_mem, count_card_multiBlockPairs b hrs]

set_option linter.unusedSectionVars false in
/-- **Eq. (22)** (`eq:multi_edges`), inside a block: the `m = e_rr / 2` edges inside block `r`,
self-loops included, can be placed in `Ω_rr = (( ((n_r, 2)), m ))` ways. -/
theorem equation22_diag (b : V → β) (r : β) (m : ℕ) :
    Nat.card {M : Multiset (Sym2 V) // (∀ z ∈ M, z ∈ multiBlockPairs b r r) ∧ M.card = m} =
      Nat.multichoose (Nat.multichoose (blockSize b r) 2) m := by
  rw [count_natCard_multiset_mem, count_card_multiBlockPairs_diag]

omit [Fintype β] in
/-- The block counts of a symmetric matrix with even diagonal are those of its multigraph in
`NetworkScience`. -/
theorem blockEdges_adj_eq (b : V → β) (G : NetworkScience.Multigraph V) (r s : β) :
    blockEdges b G.adj r s = G.blockEdges b r s := by
  rw [NetworkScience.Multigraph.blockEdges_eq_sum_ite, blockEdges]

omit [Fintype β] in
/-- A multigraph is its matrix of edge counts (`NetworkScience.Multigraph.adj_ofAdj`,
`ofAdj_adj`), so `multigraphCount` counts the multigraphs of `NetworkScience`. -/
theorem multigraphCount_eq_natCard (b : V → β) (e : β → β → ℕ) :
    multigraphCount b e =
      Nat.card {G : NetworkScience.Multigraph V // ∀ r s, G.blockEdges b r s = e r s} :=
  Nat.card_congr
    { toFun := fun A => ⟨NetworkScience.Multigraph.ofAdj A.1, fun r s => by
        rw [← blockEdges_adj_eq, NetworkScience.Multigraph.adj_ofAdj A.2.1.1 A.2.1.2]
        exact A.2.2 r s⟩
      invFun := fun G => ⟨G.1.adj, ⟨G.1.adj_comm, G.1.even_adj_self⟩, fun r s => by
        rw [blockEdges_adj_eq]
        exact G.2 r s⟩
      left_inv := fun A => Subtype.ext (NetworkScience.Multigraph.adj_ofAdj A.2.1.1 A.2.1.2)
      right_inv := fun G => Subtype.ext (NetworkScience.Multigraph.ofAdj_adj G.1) }

/-- The multigraphs with block counts `e` are counted class by class: `((N_x, k_x))` choices, with
repetition, of the `k_x` edges of the class `x` of unordered pairs of blocks among its `N_x`
places. -/
theorem count_multigraphCount_eq_prod (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) :
    multigraphCount b e = ∏ x, Nat.multichoose (#({z | Sym2.map b z = x} : Finset (Sym2 V)))
      (count_classTarget e he.1 x) := by
  rw [multigraphCount_eq_natCard]
  exact NetworkScience.Multigraph.card_blockEdges_eq_prod_sym2 b he.1 he.2

/-- The multigraphs with block counts `e` and no repeated edge are counted class by class:
`C(N_x, k_x)` choices of the `k_x` edges of the class `x` among its `N_x` places. -/
theorem count_noRepeat_eq_prod (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ r s, blockEdges b A r s = e r s) ∧
        (∀ i j, i ≠ j → A i j ≤ 1) ∧ ∀ i, A i i ≤ 2} =
      ∏ x, (#({z | Sym2.map b z = x} : Finset (Sym2 V))).choose (count_classTarget e he.1 x) := by
  rw [← card_powerset_filter_card_fiber_eq univ (Sym2.map b) (count_classTarget e he.1),
    ← Nat.card_eq_finsetCard]
  -- the multigraph whose edges are the pairs of `F`, each of them once
  let G : Finset (Sym2 V) → NetworkScience.Multigraph V :=
    fun F => ⟨fun z => if z ∈ F then 1 else 0⟩
  have hG : ∀ F, (∀ r s, (G F).blockEdges b r s = e r s) ↔
      ∀ x, #{z ∈ F | Sym2.map b z = x} = count_classTarget e he.1 x := by
    intro F
    rw [NetworkScience.Multigraph.blockEdges_eq_iff _ b he.1 he.2]
    refine forall_congr' fun x => ?_
    rw [show #{z ∈ F | Sym2.map b z = x} = ∑ z with z.map b = x, (G F).mult z by
      simp [G, inter_comm, ← filter_mem_eq_inter]]
    rfl
  symm
  refine Nat.card_eq_of_bijective (fun F => ⟨(G F.1).adj,
    ⟨(G F.1).adj_comm, (G F.1).even_adj_self⟩, fun r s => ?_, fun i j hij => ?_, fun i => ?_⟩)
    ⟨fun F F' h => ?_, ?_⟩
  · rw [blockEdges_adj_eq]
    exact (hG _).2 (mem_filter.1 F.2).2 r s
  · rw [NetworkScience.Multigraph.adj_of_ne _ hij]
    dsimp only [G]
    split_ifs <;> omega
  · rw [NetworkScience.Multigraph.adj_self]
    dsimp only [G]
    split_ifs <;> omega
  · have h' := congrArg NetworkScience.Multigraph.mult
      (NetworkScience.Multigraph.adj_injective (congrArg Subtype.val h))
    refine Subtype.ext (Finset.ext fun z => ?_)
    have hz := congrFun h' z
    dsimp only [G] at hz
    split_ifs at hz <;> simp_all
  · rintro ⟨A, hA, hAe, h1, h2⟩
    have hle : ∀ z, (NetworkScience.Multigraph.ofAdj A).mult z ≤ 1 := by
      intro z
      induction z with
      | _ i j =>
        by_cases hij : i = j
        · subst hij
          rw [NetworkScience.Multigraph.ofAdj_mult_self]
          have := h2 i
          omega
        · rw [NetworkScience.Multigraph.ofAdj_mult_of_ne (hA.1 i j) hij]
          exact h1 i j hij
    have hGA : (G {z | (NetworkScience.Multigraph.ofAdj A).mult z = 1}).adj = A := by
      rw [show G _ = NetworkScience.Multigraph.ofAdj A from
        NetworkScience.Multigraph.ext (funext fun z => ?_),
        NetworkScience.Multigraph.adj_ofAdj hA.1 hA.2]
      have := hle z
      simp only [G, mem_filter, mem_univ, true_and]
      split_ifs <;> omega
    refine ⟨⟨_, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), (hG _).1 fun r s => ?_⟩⟩,
      Subtype.ext hGA⟩
    rw [← blockEdges_adj_eq]
    exact (congrArg (blockEdges b · r s) hGA).trans (hAe r s)

/-- **Eq. (23)** (`eq:omega_multi`): the number of multigraphs with block counts `e` is
`Ω = ∏_{r ≥ s} Ω_rs`. Proof: `NetworkScience.Multigraph.card_blockEdges_eq`, which places the edges
of each class of pairs of blocks, `Ω_rs` of Eq. (22) ways, independently
(`multigraphCount_eq_natCard`). -/
theorem equation23 [LinearOrder β] (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) :
    multigraphCount b e =
      (∏ r, ∏ s with s < r, Nat.multichoose (blockSize b r * blockSize b s) (e r s)) *
        ∏ r, Nat.multichoose (Nat.multichoose (blockSize b r) 2) (e r r / 2) := by
  simp only [blockSize_eq_networkScience]
  rw [multigraphCount_eq_natCard, NetworkScience.Multigraph.card_blockEdges_eq b he.1 he.2]

/-- **Eq. (27)** (`eq:omega_multi_dir`): the number of directed multigraphs with block counts
`e` is `∏_rs ((n_r n_s, e_rs))`. Proof: `NetworkScience.Multigraph.Directed.card_blockEdges_eq`, a
directed multigraph being its matrix of edge counts. -/
theorem equation27 (b : V → β) (e : β → β → ℕ) :
    directedMultigraphCount b e =
      ∏ r, ∏ s, Nat.multichoose (blockSize b r * blockSize b s) (e r s) := by
  simp only [blockSize_eq_networkScience]
  rw [← NetworkScience.Multigraph.Directed.card_blockEdges_eq b e, directedMultigraphCount]
  have hb : ∀ (G : NetworkScience.Multigraph.Directed V) (r s : β),
      blockEdges b G.adj r s = G.blockEdges b r s := fun G r s => by
    rw [NetworkScience.Multigraph.Directed.blockEdges_eq_sum_ite, blockEdges]
  exact Nat.card_congr
    { toFun := fun A => ⟨⟨A.1⟩, fun r s => by rw [← hb]; exact A.2 r s⟩
      invFun := fun G => ⟨G.1.adj, fun r s => by rw [hb]; exact G.2 r s⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The class counts are bounded by the block counts:
`∑_x 2 k_x² / N_x ≤ ∑_rs e_rs² / (n_r n_s)`, with equality on the classes `s(r, s)`, `r ≠ s`,
whose two ordered pairs `(r, s)` and `(s, r)` both appear on the right. -/
theorem count_sum_classTarget_sq_le (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) :
    ∑ x, 2 * (count_classTarget e he.1 x : ℝ) ^ 2 /
        (#({z | Sym2.map b z = x} : Finset (Sym2 V)) : ℝ) ≤
      ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (blockSize b r * blockSize b s) := by
  rw [← Fintype.sum_prod_type' (fun r s => (e r s : ℝ) ^ 2 / (blockSize b r * blockSize b s)),
    ← sum_fiberwise univ (fun p : β × β => s(p.1, p.2))]
  refine sum_le_sum fun x _ => ?_
  induction x with
  | _ r s =>
    rw [count_sum_sym2_fiber (fun p : β × β =>
      (e p.1 p.2 : ℝ) ^ 2 / (blockSize b p.1 * blockSize b p.2)), count_classTarget_mk,
      count_filter_eq_multiBlockPairs]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, ite_eq_left rfl, count_card_multiBlockPairs_diag, Nat.multichoose_eq,
        Nat.add_succ_sub_one]
      have hden : (((blockSize b r + 1).choose 2 : ℕ) : ℝ) =
          ((blockSize b r : ℝ) + 1) * blockSize b r / 2 := by
        rw [Nat.cast_choose_two]
        push_cast
        ring
      rw [hden]
      set n : ℝ := (blockSize b r : ℝ)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hk : ((e r r / 2 : ℕ) : ℝ) ≤ (e r r : ℝ) / 2 := Nat.cast_div_le
      have hk0 : (0 : ℝ) ≤ ((e r r / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hk2 : (2 * ((e r r / 2 : ℕ) : ℝ)) ^ 2 ≤ (e r r : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rcases hn.eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · rw [div_le_div_iff₀ (div_pos (mul_pos (by linarith) hpos) two_pos) (mul_pos hpos hpos)]
        nlinarith [mul_le_mul_of_nonneg_right hk2 (mul_nonneg hn hn),
          mul_nonneg (sq_nonneg (e r r : ℝ)) hn]
    · rw [ite_eq_right hrs, ite_eq_right hrs, count_card_multiBlockPairs b hrs, he.1 s r]
      push_cast
      rw [mul_comm (blockSize b s : ℝ)]
      exact le_of_eq (by ring)

/-- In the sparse limit the probability of observing multiple edges vanishes
(`claim:multi_simple_same`): the fraction of the multigraphs of the ensemble with no repeated
edge (at most one edge between two vertices, at most one self-loop at a vertex) is at least
`1 - ∑_rs e_rs² / (n_r n_s)`. -/
theorem multi_simple_same (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    1 - ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (blockSize b r * blockSize b s) ≤
      (Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ r s, blockEdges b A r s = e r s) ∧
          (∀ i j, i ≠ j → A i j ≤ 1) ∧ ∀ i, A i i ≤ 2} : ℝ) / multigraphCount b e := by
  have hNk : ∀ x : Sym2 β, #({z | Sym2.map b z = x} : Finset (Sym2 V)) = 0 →
      count_classTarget e he.1 x = 0 := by
    intro x
    induction x with
    | _ r s =>
      rw [count_filter_eq_multiBlockPairs, count_classTarget_mk]
      by_cases hrs : r = s
      · subst hrs
        rw [count_card_multiBlockPairs_diag, ite_eq_left rfl, Nat.multichoose_eq,
          Nat.add_succ_sub_one, Nat.choose_eq_zero_iff]
        intro h0
        rw [hne r r (by rw [show blockSize b r = 0 by omega, zero_mul])]
      · rw [count_card_multiBlockPairs b hrs, ite_eq_right hrs]
        exact hne r s
  rw [count_noRepeat_eq_prod b he, count_multigraphCount_eq_prod b he]
  refine le_trans ?_ (count_prod_choose_div_ge _ _ hNk)
  have hsum := count_sum_classTarget_sq_le b he
  have hle : ∑ x, (count_classTarget e he.1 x : ℝ) ^ 2 /
        (#({z | Sym2.map b z = x} : Finset (Sym2 V)) : ℝ) ≤
      ∑ x, 2 * (count_classTarget e he.1 x : ℝ) ^ 2 /
        (#({z | Sym2.map b z = x} : Finset (Sym2 V)) : ℝ) := by
    refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := sq_nonneg (count_classTarget e he.1 x : ℝ)
    linarith
  linarith

/-- In the sparse limit the multigraph ensemble has the entropy of the multigraphs without
repeated edges up to `∑_rs e_rs² / (n_r n_s)` (`claim:multi_simple_same`), the order of the term
that Eq. (26) drops: when `e_rs ≤ n_r n_s / 2` and `e_rr ≤ n_r (n_r + 1) / 2`,
`ln #{no repeated edge} ≥ ln Ω - ∑_rs e_rs² / (n_r n_s)`. The probability of a repeated edge does
not vanish at a fixed mean degree; the paper's "since the probability of observing multiple edges
vanishes" holds when `∑_rs e_rs² / (n_r n_s) → 0` (`multi_simple_same`).

The comparison is with the multigraphs that repeat no edge, a single self-loop at a vertex being
allowed (the simple graphs differ from them by the self-pairs of each block, an effect of the order
of the term `e_rr / (2 n_r)` of Eq. (24)).

Departure from the paper: the paper's reason, that the probability of multiple edges vanishes, does
not hold at a fixed mean degree; the entropies are compared directly, class by class, through
`ln ((N, k)) - ln C(N, k) ≤ 2 k² / N`. -/
theorem multi_simple_same_entropy (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ r s, r ≠ s → 2 * e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, 2 * e r r ≤ blockSize b r * (blockSize b r + 1)) :
    log (multigraphCount b e) - ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (blockSize b r * blockSize b s) ≤
      log (Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ r s, blockEdges b A r s = e r s) ∧
          (∀ i j, i ≠ j → A i j ≤ 1) ∧ ∀ i, A i i ≤ 2}) := by
  have h2k : ∀ x : Sym2 β,
      2 * count_classTarget e he.1 x ≤ #({z | Sym2.map b z = x} : Finset (Sym2 V)) := by
    intro x
    induction x with
    | _ r s =>
      rw [count_filter_eq_multiBlockPairs, count_classTarget_mk]
      by_cases hrs : r = s
      · subst hrs
        rw [count_card_multiBlockPairs_diag, ite_eq_left rfl, Nat.multichoose_eq,
          Nat.add_succ_sub_one, Nat.choose_two_right, Nat.add_sub_cancel,
          Nat.mul_comm (blockSize b r + 1)]
        have := hdiag r
        omega
      · rw [count_card_multiBlockPairs b hrs, ite_eq_right hrs]
        exact hoff r s hrs
  rw [count_noRepeat_eq_prod b he, count_multigraphCount_eq_prod b he]
  have hsum := count_sum_classTarget_sq_le b he
  have hlog := count_log_prod_le _ _ h2k
  linarith

set_option linter.unusedSectionVars false in
/-- The block counts of a multigraph add up to `∑_ij A_ij = 2E`, a self-loop counting `2`. -/
theorem sum_blockEdges_multigraph (b : V → β) (A : V → V → ℕ) :
    ∑ r, ∑ s, blockEdges b A r s = ∑ i, ∑ j, A i j :=
  count_sum_blockEdges b A

end Count
end Peixoto2012
