module

public import Peixoto2012.Defs
public import NetworkScience.Count.SimpleGraphs
public import NetworkScience.Count.Directed
public import NetworkScience.ForMathlib.Combinatorics.ClassCount
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Sym2
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Sec. III A: the number of simple graphs with given block counts

Eqs. (1)-(2), the count of simple graphs, and Eq. (8), the count of directed graphs: as printed,
with self-loops (`Ω_rr = C(n_r², e_rr)`), and without them, as the paper's simple graphs are.

An edge `{i, j}` lies in the class `s(b i, b j)` of unordered pairs of blocks, and a simple graph
has block counts `e` exactly when its edge set has `e_rs` edges in the class `s(r, s)` for `r ≠ s`
and `e_rr / 2` in the class `s(r, r)`. The edges of the different classes are chosen
independently, so the number of graphs is the product over the classes of the number of choices
in each (`Finset.card_powerset_filter_card_fiber_eq`), which is `Ω_rs` of Eq. (1). A directed
graph is a set of ordered pairs, sorted into the classes `(b i, b j)`. -/

@[expose] public section

namespace Peixoto2012

open Finset

variable {V β : Type*}

/-- The unordered pairs `{i, j}` of distinct vertices with `i` in block `r` and `j` in block `s`:
the places for an edge between `r` and `s` in a simple graph. -/
noncomputable def blockPairs [Fintype V] (b : V → β) (r s : β) : Finset (Sym2 V) := by
  classical exact {z | ¬ z.IsDiag ∧ ∃ i j, z = s(i, j) ∧ b i = r ∧ b j = s}

/-! ### Sums over the ordered pairs of an unordered pair -/

section Sym2Fiber

variable {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]

/-- The ordered pairs `p` with `s(p.1, p.2) = s(i, j)` are `(i, j)` and `(j, i)`: a sum over them
is `F (i, i)` on the diagonal and `F (i, j) + F (j, i)` off it. -/
theorem count_sum_sym2_fiber (F : α × α → M) (i j : α) :
    ∑ p with s(p.1, p.2) = s(i, j), F p = if i = j then F (i, i) else F (i, j) + F (j, i) := by
  have hfib : ({p | s(p.1, p.2) = s(i, j)} : Finset (α × α)) = {(i, j), (j, i)} := by
    ext ⟨a, c⟩
    simp
  rw [hfib]
  split_ifs with h
  · subst h
    simp
  · rw [sum_pair]
    intro hc
    exact h (Prod.ext_iff.1 hc).1

end Sym2Fiber

/-- Two subtypes have the same cardinality when maps in both directions, inverse to each other on
them, carry each onto the other. -/
theorem count_natCard_congr {X Y : Type*} {P : X → Prop} {Q : Y → Prop} (f : X → Y) (g : Y → X)
    (hf : ∀ x, P x → Q (f x)) (hg : ∀ y, Q y → P (g y)) (hgf : ∀ x, P x → g (f x) = x)
    (hfg : ∀ y, Q y → f (g y) = y) : Nat.card {x // P x} = Nat.card {y // Q y} :=
  Nat.card_congr
    { toFun := fun x => ⟨f x, hf x x.2⟩
      invFun := fun y => ⟨g y, hg y y.2⟩
      left_inv := fun x => Subtype.ext (hgf x x.2)
      right_inv := fun y => Subtype.ext (hfg y y.2) }

/-! ### The classes of unordered pairs of blocks -/

section Classes

variable [DecidableEq β]

/-- The number of edges that symmetric block counts `e` prescribe in the class `s(r, s)` of
unordered pairs of blocks: `e_rs` between two blocks, `e_rr / 2` inside a block. -/
def count_classTarget (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) : Sym2 β → ℕ :=
  Sym2.lift ⟨fun r s => if r = s then e r s / 2 else e r s, fun r s => by
    by_cases h : r = s
    · subst h
      rfl
    · dsimp only
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), he]⟩

theorem count_classTarget_mk (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) (r s : β) :
    count_classTarget e he s(r, s) = if r = s then e r s / 2 else e r s :=
  rfl

/-- A count `C` of edges in each class of unordered pairs of blocks is the one prescribed by `e`
exactly when the block counts it gives, `C s(r, s)` between two blocks and `2 C s(r, r)` inside a
block, are `e`. -/
theorem count_forall_classTarget_iff {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (C : Sym2 β → ℕ) :
    (∀ x, C x = count_classTarget e he.1 x) ↔
      ∀ r s, (if r = s then 2 else 1) * C s(r, s) = e r s := by
  constructor
  · intro h r s
    rw [h, count_classTarget_mk]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.1 (he.2 r))
    · rw [ite_eq_right hrs, ite_eq_right hrs, one_mul]
  · intro h x
    induction x with
    | _ r s =>
      have hrs := h r s
      rw [count_classTarget_mk]
      by_cases h' : r = s
      · rw [ite_eq_left h'] at hrs ⊢
        omega
      · rw [ite_eq_right h'] at hrs ⊢
        omega

end Classes

section Count

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq V] [Fintype β] in
/-- `n_r` is the number of vertices `i` with `b i = r`. -/
theorem count_blockSize_eq_card (b : V → β) (r : β) : blockSize b r = #{i | b i = r} := by
  rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [DecidableEq V] [Fintype β] in
/-- `e_rs` as a sum over the ordered pairs of vertices. -/
theorem count_blockEdges_eq_sum (b : V → β) (A : V → V → ℕ) (r s : β) :
    blockEdges b A r s = ∑ p : V × V, if (b p.1, b p.2) = (r, s) then A p.1 p.2 else 0 := by
  simp only [blockEdges, Prod.mk.injEq]
  exact (Fintype.sum_prod_type' (fun i j => if b i = r ∧ b j = s then A i j else 0)).symm

omit [DecidableEq V] in
/-- `∑_rs e_rs = ∑_ij A_ij`: the block counts regroup the entries of the matrix. -/
theorem count_sum_blockEdges (b : V → β) (A : V → V → ℕ) :
    ∑ r, ∑ s, blockEdges b A r s = ∑ i, ∑ j, A i j := by
  simp_rw [count_blockEdges_eq_sum]
  rw [← Fintype.sum_prod_type' (fun r s => ∑ p : V × V,
      if (b p.1, b p.2) = (r, s) then A p.1 p.2 else 0), sum_comm]
  simp_rw [Prod.mk.eta, sum_ite_eq, mem_univ, ite_true]
  exact Fintype.sum_prod_type' (fun i j => A i j)

omit [Fintype β] in
/-- The block counts of a matrix given by a count `c` of the unordered pairs, an unordered pair
`{i, j}` with `i ≠ j` adding `c {i, j}` to `A i j` and to `A j i`, and a pair `{i, i}` adding
`2 c {i, i}` to `A i i`: the block counts are `c` summed over the class `s(r, s)`, twice inside a
block. -/
theorem count_blockEdges_sym2 (b : V → β) (c : Sym2 V → ℕ) (r s : β) :
    blockEdges b (fun i j => (if i = j then 2 else 1) * c s(i, j)) r s =
      (if r = s then 2 else 1) * ∑ z with Sym2.map b z = s(r, s), c z := by
  rw [count_blockEdges_eq_sum, ← sum_fiberwise univ (fun p : V × V => s(p.1, p.2)), sum_filter,
    mul_sum]
  refine sum_congr rfl fun z _ => ?_
  induction z with
  | _ i j =>
    rw [count_sum_sym2_fiber (fun p : V × V => if (b p.1, b p.2) = (r, s) then
      (if p.1 = p.2 then 2 else 1) * c s(p.1, p.2) else 0)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      dsimp only
      rw [ite_eq_left rfl, Sym2.map_mk]
      simp only [Prod.mk.injEq, Sym2.eq_iff]
      by_cases h1 : b i = r ∧ b i = s
      · rw [ite_eq_left h1, ite_eq_left (h1.1.symm.trans h1.2), ite_eq_left (Or.inl h1)]
      · have h2 : ¬ (b i = r ∧ b i = s ∨ b i = s ∧ b i = r) := by
          rintro (h | h)
          exacts [h1 h, h1 ⟨h.2, h.1⟩]
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right hij]
      dsimp only
      rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), Sym2.eq_swap (a := j), one_mul,
        Sym2.map_mk]
      simp only [Prod.mk.injEq, Sym2.eq_iff]
      by_cases hA : b i = r ∧ b j = s <;> by_cases hB : b j = r ∧ b i = s
      · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (hA.1.symm.trans hB.2),
          ite_eq_left (Or.inl hA), two_mul]
      · have hrs : r ≠ s := fun h => hB ⟨hA.2.trans h.symm, hA.1.trans h⟩
        rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hrs, ite_eq_left (Or.inl hA), one_mul,
          add_zero]
      · have hrs : r ≠ s := fun h => hA ⟨hB.2.trans h.symm, hB.1.trans h⟩
        rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hrs, ite_eq_left (Or.inr ⟨hB.2, hB.1⟩),
          one_mul, zero_add]
      · have hC : ¬ (b i = r ∧ b j = s ∨ b i = s ∧ b j = r) := by
          rintro (h | h)
          exacts [hA h, hB ⟨h.2, h.1⟩]
        rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, mul_zero, add_zero]

omit [Fintype β] in
/-- The block counts of the matrix of a set `F` of unordered pairs (a pair `{i, j}` with `i ≠ j`
adding `1` to `A i j` and to `A j i`, a pair `{i, i}` adding `2` to `A i i`): the number of pairs
of `F` in the class `s(r, s)`, twice inside a block. -/
theorem count_blockEdges_indicator (b : V → β) (F : Finset (Sym2 V)) (r s : β) :
    blockEdges b (fun i j => (if i = j then 2 else 1) * if s(i, j) ∈ F then 1 else 0) r s =
      (if r = s then 2 else 1) * #{z ∈ F | Sym2.map b z = s(r, s)} := by
  rw [count_blockEdges_sym2 b (fun z => if z ∈ F then 1 else 0), ← sum_filter,
    ← card_eq_sum_ones, filter_filter]
  congr 2
  ext z
  simp [and_comm]

omit [DecidableEq V] [Fintype β] [DecidableEq β] in
/-- The unordered pairs `{i, j}`, `i ≠ j`, of the class `s(r, s)` are the places `blockPairs b r s`
for an edge between `r` and `s`. -/
theorem count_mem_blockPairs (b : V → β) (r s : β) (z : Sym2 V) :
    z ∈ blockPairs b r s ↔ ¬ z.IsDiag ∧ Sym2.map b z = s(r, s) := by
  classical
  simp only [blockPairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hd, i, j, rfl, hi, hj⟩
    exact ⟨hd, by rw [Sym2.map_mk, hi, hj]⟩
  · rintro ⟨hd, hm⟩
    refine ⟨hd, ?_⟩
    induction z with
    | _ i j =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, j, rfl, h1, h2⟩
      · exact ⟨j, i, Sym2.eq_swap, h2, h1⟩

omit [Fintype β] in
/-- Between two blocks `r ≠ s` there are `n_r n_s` places for an edge. -/
theorem count_card_blockPairs (b : V → β) {r s : β} (hrs : r ≠ s) :
    #(blockPairs b r s) = blockSize b r * blockSize b s := by
  have himage : blockPairs b r s =
      (({i | b i = r} : Finset V) ×ˢ ({j | b j = s} : Finset V)).image
        (fun p : V × V => s(p.1, p.2)) := by
    ext z
    rw [count_mem_blockPairs]
    simp only [mem_image, mem_product, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨hd, hm⟩
      induction z with
      | _ i j =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨i, j, ⟨h1, h2⟩, rfl⟩
        · exact ⟨j, i, ⟨h2, h1⟩, Sym2.eq_swap⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨?_, by rw [Sym2.map_mk, hi, hj]⟩
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact hrs (hi.symm.trans hj)
  rw [himage, card_image_of_injOn, card_product, count_blockSize_eq_card,
    count_blockSize_eq_card]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' heq
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
    Set.mem_ofPred_eq] at hp hp'
  simp only [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (hp.1.symm.trans hp'.2) hrs

omit [Fintype β] in
/-- Inside block `r` there are `C(n_r, 2)` places for an edge. -/
theorem count_card_blockPairs_diag (b : V → β) (r : β) :
    #(blockPairs b r r) = (blockSize b r).choose 2 := by
  have himage : blockPairs b r r =
      ({i | b i = r} : Finset V).offDiag.image Sym2.mk.uncurry := by
    ext z
    rw [count_mem_blockPairs]
    simp only [mem_image, mem_offDiag, mem_filter, mem_univ, true_and, Prod.exists,
      Function.uncurry_apply_pair]
    constructor
    · rintro ⟨hd, hm⟩
      induction z with
      | _ i j =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rw [Sym2.mk_isDiag_iff] at hd
        exact ⟨i, j, ⟨hm.elim (·.1) (·.1), hm.elim (·.2) (·.2), hd⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj, hij⟩, rfl⟩
      exact ⟨Sym2.mk_isDiag_iff.not.2 hij, by rw [Sym2.map_mk, hi, hj]⟩
  rw [himage, Sym2.card_image_offDiag, count_blockSize_eq_card]

set_option linter.unusedSectionVars false in
/-- **Eq. (1)** (`eq:simle_edges`), between two blocks: the edges between blocks `r ≠ s` can be
chosen in `Ω_rs = C(n_r n_s, m)` ways when there are `m` of them. -/
theorem equation1 (b : V → β) {r s : β} (hrs : r ≠ s) (m : ℕ) :
    #((blockPairs b r s).powersetCard m) = (blockSize b r * blockSize b s).choose m := by
  rw [card_powersetCard, count_card_blockPairs b hrs]

set_option linter.unusedSectionVars false in
/-- **Eq. (1)** (`eq:simle_edges`), inside a block: the `m = e_rr / 2` edges inside block `r` can
be chosen in `Ω_rr = C(C(n_r, 2), m)` ways. -/
theorem equation1_diag (b : V → β) (r : β) (m : ℕ) :
    #((blockPairs b r r).powersetCard m) = ((blockSize b r).choose 2).choose m := by
  rw [card_powersetCard, count_card_blockPairs_diag]

/-! ### Eqs. (2) and (8), from the counts of `NetworkScience`

The collection's root library states these counts for the multigraph of a simple graph and the
directed multigraph of a digraph, `NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq` and
`NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq`, proved by the argument above, class
by class. The bridges identify their block counts and block sizes with this library's. -/

omit [DecidableEq V] [Fintype β] in
/-- The block sizes are those of `NetworkScience`. -/
theorem blockSize_eq_networkScience (b : V → β) (r : β) :
    blockSize b r = NetworkScience.blockSize b r :=
  (NetworkScience.blockSize_eq_card b r).symm

omit [Fintype β] in
/-- The block counts of a simple graph are those of its multigraph in `NetworkScience`. -/
theorem blockEdges_simpleAdj_eq (b : V → β) (G : SimpleGraph V) [DecidableRel G.Adj] (r s : β) :
    blockEdges b (simpleAdj G) r s =
      (NetworkScience.Multigraph.ofSimpleGraph G).blockEdges b r s := by
  rw [NetworkScience.Multigraph.blockEdges_eq_sum_ite, blockEdges]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [NetworkScience.Multigraph.adj_ofSimpleGraph, simpleAdj]
  split_ifs <;> simp_all

omit [DecidableEq V] [Fintype β] in
/-- The block counts of a digraph are those of its directed multigraph in `NetworkScience`. -/
theorem blockEdges_digraphAdj_eq (b : V → β) (G : Digraph V) [DecidableRel G.Adj] (r s : β) :
    blockEdges b (digraphAdj G) r s =
      (NetworkScience.Multigraph.Directed.ofDigraph G).blockEdges b r s := by
  rw [NetworkScience.Multigraph.Directed.blockEdges_eq_sum_ite, blockEdges]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [digraphAdj, NetworkScience.Multigraph.Directed.ofDigraph]
  split_ifs <;> simp_all

/-- **Eq. (2)** (`eq:omega_prod`): the number of simple graphs with block counts `e` is
`Ω = ∏_{r ≥ s} Ω_rs`. Proof: `NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq`, which
chooses the edges of each class of pairs of blocks, `Ω_rs` of Eq. (1) ways, independently. -/
theorem equation2 [LinearOrder β] (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    simpleCount b e =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, ((blockSize b r).choose 2).choose (e r r / 2) := by
  classical
  simp only [blockSize_eq_networkScience]
  rw [← NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq b he.1 he.2, simpleCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun G =>
    forall₂_congr fun r s => by rw [blockEdges_simpleAdj_eq])

/-- **Eq. (8)** (`eq:omega_dir`), as printed: the number of directed graphs with block counts
`e`, at most one edge from each vertex to each vertex and self-loops allowed, is
`∏_rs C(n_r n_s, e_rs)`. Proof: `NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq`. -/
theorem equation8 (b : V → β) (e : β → β → ℕ) :
    digraphCount b e = ∏ r, ∏ s, (blockSize b r * blockSize b s).choose (e r s) := by
  classical
  simp only [blockSize_eq_networkScience]
  rw [← NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq b e, digraphCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun G =>
    forall₂_congr fun r s => by rw [blockEdges_digraphAdj_eq])

/-- **Eq. (8)** (`eq:omega_dir`), for the paper's simple graphs (no self-loops): the diagonal
factors are `C(n_r (n_r - 1), e_rr)`. Correction of the paper: the printed `Ω_rr = C(n_r², e_rr)`
counts self-loops. Proof: `NetworkScience.Multigraph.Directed.card_digraph_loopless_blockEdges_eq`. -/
theorem equation8_loopless (b : V → β) (e : β → β → ℕ) :
    looplessDigraphCount b e =
      (∏ r, ∏ s with s ≠ r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, (blockSize b r * (blockSize b r - 1)).choose (e r r) := by
  classical
  simp only [blockSize_eq_networkScience]
  rw [← NetworkScience.Multigraph.Directed.card_digraph_loopless_blockEdges_eq b e,
    looplessDigraphCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun G =>
    and_congr_right' (forall₂_congr fun r s => by rw [blockEdges_digraphAdj_eq]))

set_option linter.unusedSectionVars false in
/-- The block counts of a simple graph add up to twice its number of edges (`∑_rs e_rs = 2E`). -/
theorem sum_blockEdges_simpleAdj (b : V → β) (G : SimpleGraph V) :
    ∑ r, ∑ s, blockEdges b (simpleAdj G) r s = 2 * Nat.card G.edgeSet := by
  classical
  rw [count_sum_blockEdges, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun i _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]
  simp [simpleAdj]

end Count

end Peixoto2012
