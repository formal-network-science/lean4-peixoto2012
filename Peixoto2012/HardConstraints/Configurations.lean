module

public import Peixoto2012.SimpleGraphs.SoftDegree
public import NetworkScience.ForMathlib.Combinatorics.Pairing
public import Peixoto2012.External.King2004.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Sec. V A: configurations

The half-edges form a finite type `S`; the half-edge `s` belongs to the vertex `v s`, so vertex
`i` has degree `k_i = #{s | v s = i}`. A configuration is a pairing `σ` of the half-edges
(`IsPairing`); its block counts are `e_rs = #{s | b (v s) = r ∧ b (v (σ s)) = s}`, the diagonal
counting each internal edge twice, and the multigraph it makes has the matrix
`A_ij = #{s | v s = i ∧ v (σ s) = j}`, with `A_ii` twice the number of self-loops at `i`.

* Eq. (37): the half-edges of block `r` are assigned to blocks in `e_r! / ∏_s e_rs!` ways.
* Eq. (38): two sets of `e_rs` half-edges are paired in `e_rs!` ways, a set of `e_rr` half-edges
  in `(e_rr - 1)!!` ways.
* Eq. (39): the number of configurations with block counts `e`, divided by `∏_i k_i!`.
* Eq. (35) in its exact global form: every simple graph comes from `∏_i k_i!` configurations, so
  the number of simple graphs is that of simple configurations divided by `∏_i k_i!`; multigraphs
  are not equiprobable.
* Eqs. (40)-(43): the entropy of (39) with Stirling's approximation, explicit error bounds, its
  difference with Eq. (18), and the directed configurations. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {S V β : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] [Fintype β]
  [DecidableEq β]

/-- The degree `k_i = #{s | v s = i}` of vertex `i`. -/
def halfEdgeDegree (v : S → V) (i : V) : ℕ := #{s | v s = i}

/-- The number of configurations whose block counts are `e`. -/
noncomputable def configurationCount (v : S → V) (b : V → β) (e : β → β → ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s}

/-- The matrix of edge counts of the multigraph that the configuration `σ` makes. -/
def configurationMatrix (v : S → V) (σ : Equiv.Perm S) : V → V → ℕ := classPairCount v σ

private lemma conf_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    #{x | p x} = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A configuration is a pairing in the sense of `Equiv.Perm.IsPairing`. -/
private lemma conf_isPairing_iff {T : Type*} (σ : Equiv.Perm T) :
    IsPairing σ ↔ Equiv.Perm.IsPairing σ :=
  Iff.rfl

/-- The class-pair counts are those of `Equiv.Perm.classPairCount`. -/
private lemma conf_classPairCount_eq {T γ : Type*} [Fintype T] [DecidableEq γ] (c : T → γ)
    (σ : Equiv.Perm T) : classPairCount c σ = Equiv.Perm.classPairCount c σ :=
  rfl

omit [DecidableEq S] [Fintype β] in
/-- The block counts of a configuration are those of the multigraph it makes:
`e_rs = ∑_{i ∈ r} ∑_{j ∈ s} A_ij`. -/
private lemma conf_classPairCount_block (v : S → V) (b : V → β) (σ : Equiv.Perm S) (r s : β) :
    classPairCount (b ∘ v) σ r s = blockEdges b (configurationMatrix v σ) r s := by
  rw [conf_classPairCount_eq, Equiv.Perm.classPairCount_comp v b σ r s, blockEdges]
  simp only [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : b i = r
  · simp only [hi, true_and, ite_true]
    rfl
  · simp [hi]

/-- The multigraph that a configuration makes: its matrix is symmetric with even diagonal, and its
rows add up to the degrees. -/
private lemma conf_isMultigraph (v : S → V) {σ : Equiv.Perm S} (hσ : IsPairing σ) :
    IsMultigraph (configurationMatrix v σ) ∧
      ∀ i, ∑ j, configurationMatrix v σ i j = halfEdgeDegree v i :=
  ⟨⟨Equiv.Perm.classPairCount_symm v hσ, Equiv.Perm.even_classPairCount_self v hσ⟩,
    Equiv.Perm.sum_classPairCount v σ⟩

/-- The bijections `f : A ≃ B` that preserve labels `LA`, `LB` with fibers of equal sizes number
`∏_p n_p!`, `n_p` the size of the fiber of `p`: such a bijection is a bijection between the
fibers of each label. -/
theorem conf_card_equiv_fiber {A B γ : Type*} [Fintype A] [Fintype B] [Fintype γ]
    (LA : A → γ) (LB : B → γ) (h : ∀ p, Nat.card {x // LA x = p} = Nat.card {y // LB y = p}) :
    Nat.card {f : A ≃ B // ∀ x, LB (f x) = LA x} = ∏ p, (Nat.card {x // LA x = p}).factorial := by
  classical
  let e : {f : A ≃ B // ∀ x, LB (f x) = LA x} ≃ ∀ p, ({x // LA x = p} ≃ {y // LB y = p}) :=
    { toFun := fun f p => f.1.subtypeEquiv (fun x => by rw [f.2 x])
      invFun := fun E => ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩
      left_inv := fun f => by
        ext x
        simp [Equiv.ofFiberEquiv]
      right_inv := fun E => by
        funext p
        ext ⟨x, hx⟩
        subst hx
        rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv
    (Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h p])),
    Nat.card_eq_fintype_card]

/-- **Eq. (37)** (`eq:omega_r`): the half-edges of block `r` (a finite type `T` of size `e_r`) are
assigned to the blocks, `e_rs` of them to block `s`, in `e_r! / ∏_s e_rs!` ways.

The `e_r!` orderings of `T` (bijections `T ≃ Σ_s Fin e_rs`) are the assignments `f` together
with an ordering of each class `{t | f t = s}`, of which there are `∏_s e_rs!`. -/
theorem equation37 {T : Type*} [Fintype T] [DecidableEq T] (k : β → ℕ)
    (hk : ∑ s, k s = Fintype.card T) :
    Nat.card {f : T → β // ∀ s, #{t | f t = s} = k s} = Nat.multinomial univ k := by
  have hfib : ∀ s, Nat.card {y : (Σ s, Fin (k s)) // y.1 = s} = k s := fun s => by
    rw [Nat.card_congr (Equiv.sigmaSubtype s), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card T = Fintype.card (Σ s, Fin (k s)) := by
    rw [Fintype.card_sigma]; simp [hk]
  have hT : Nat.card (T ≃ Σ s, Fin (k s)) = (Fintype.card T).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
  -- the blocks that an ordering assigns to the elements of `T`
  let Φ : (T ≃ Σ s, Fin (k s)) → {f : T → β // ∀ s, #{t | f t = s} = k s} := fun φ =>
    ⟨fun t => (φ t).1, fun s => by
      rw [conf_card_filter, ← hfib s]
      exact Nat.card_congr (φ.subtypeEquiv fun t => Iff.rfl)⟩
  have hfiber : ∀ f, Nat.card {φ // Φ φ = f} = ∏ s, (k s).factorial := fun f => by
    have hf : ∀ s, Nat.card {t // f.1 t = s} = k s := fun s => by
      rw [← conf_card_filter, f.2 s]
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun φ => ∀ t, (φ t).1 = f.1 t)
      fun φ => by simp [Φ, Subtype.ext_iff, funext_iff]),
      conf_card_equiv_fiber f.1 Sigma.fst fun s => by rw [hf, hfib]]
    simp only [hf]
  have key : (Fintype.card T).factorial =
      Nat.card {f : T → β // ∀ s, #{t | f t = s} = k s} * ∏ s, (k s).factorial := by
    rw [← hT, ← Nat.card_congr (Equiv.sigmaFiberEquiv Φ), Nat.card_sigma]
    simp only [hfiber, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hspec := Nat.multinomial_spec univ k
  rw [hk, key, mul_comm] at hspec
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun s _ => Nat.factorial_pos _) hspec.symm

/-- **Eq. (38)** (`eq:pairings`), between two blocks: two sets of `e_rs` half-edges are paired in
`e_rs!` ways. -/
theorem equation38 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (h : Fintype.card X = Fintype.card Y) :
    Fintype.card (X ≃ Y) = (Fintype.card X).factorial :=
  Fintype.card_equiv (Fintype.equivOfCardEq h)

/-- **Eq. (38)** (`eq:pairings`), inside a block: a set of `e_rr` half-edges (`e_rr` even) is
paired in `(e_rr - 1)!!` ways. -/
theorem equation38_diag {T : Type*} [Fintype T] [DecidableEq T] (h : Even (Fintype.card T)) :
    Nat.card {σ : Equiv.Perm T // IsPairing σ} = (Fintype.card T - 1).doubleFactorial :=
  Equiv.Perm.card_isPairing h

omit [Fintype V] [DecidableEq V] in
/-- **Eq. (39)** (`eq:confs`), the count: the configurations with block counts `e` number
`∏_r (e_r! / ∏_s e_rs!) ∏_{r < s} e_rs! ∏_r (e_rr - 1)!!`, when `e` is symmetric with even
diagonal and `e_r = ∑_s e_rs` is the number of half-edges of block `r`. -/
theorem equation39 [LinearOrder β] (v : S → V) (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    configurationCount v b e =
      (∏ r, Nat.multinomial univ (e r)) * (∏ r, ∏ s with r < s, (e r s).factorial) *
        ∏ r, (e r r - 1).doubleFactorial := by
  obtain rfl : ‹DecidableEq β› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  refine Eq.trans ?_ (Equiv.Perm.card_isPairing_classPairCount (b ∘ v) he.1 he.2 hrow)
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => and_congr (conf_isPairing_iff σ)
    ⟨fun h => funext fun r => funext fun s => h r s, fun h r s => congrFun (congrFun h r) s⟩)

/-- Eq. (39) as the paper writes it: `Ω = ∏_r Ω_r ∏_{s ≥ r} Ω_rs / ∏_k (k!)^{N_k}`, the number of
configurations divided by `∏_i k_i!`. -/
noncomputable def configurationOmega (v : S → V) (b : V → β) (e : β → β → ℕ) : ℝ :=
  configurationCount v b e / ∏ i, ((halfEdgeDegree v i).factorial : ℝ)

/-- The configurations that make a multigraph are fewer when it has parallel edges
(`claim:king_mfact`, Sec. V C, after King and Newman): a multigraph with `A_ij` edges between
`i ≠ j` and `A_ii / 2` self-loops at `i` comes from
`∏_i k_i! / (∏_{i < j} A_ij! ∏_i A_ii!!)` configurations.

Proof: King's count (`External.King2004.card_pairings_makes`) with `w_ij = A_ij` for `i ≠ j`
and `w_ii = A_ii / 2`, using `A_ii!! = (2 w_ii)!! = 2^{w_ii} w_ii!`. -/
theorem king_mfact [LinearOrder V] (v : S → V) {A : V → V → ℕ} (hA : IsMultigraph A)
    (hk : ∀ i, ∑ j, A i j = halfEdgeDegree v i) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = A} *
        (∏ i, ∏ j with i < j, (A i j).factorial) * ∏ i, (A i i).doubleFactorial =
      ∏ i, (halfEdgeDegree v i).factorial := by
  set w : V → V → ℕ := fun i j => if i = j then A i i / 2 else A i j with hw
  have hdiag : ∀ i, 2 * w i i = A i i := fun i => by
    simp only [hw, ite_eq_left rfl]
    exact Nat.two_mul_div_two_of_even (hA.2 i)
  have hoff : ∀ i j, i ≠ j → w i j = A i j := fun i j h => by simp [hw, h]
  have hsymm : ∀ i j, w i j = w j i := fun i j => by
    by_cases h : i = j
    · subst h
      rfl
    · rw [hoff i j h, hoff j i (Ne.symm h), hA.1]
  have hdeg : ∀ i, (∑ j with j ≠ i, w i j) + 2 * w i i = #{s | v s = i} := fun i => by
    change _ = halfEdgeDegree v i
    rw [hdiag, ← hk i, ← sum_filter_add_sum_filter_not univ (fun j => j ≠ i)]
    congr 1
    · exact sum_congr rfl fun j hj => hoff i j (Ne.symm (mem_filter.1 hj).2)
    · simp only [ne_eq, not_not, filter_eq', mem_univ, ite_true, sum_singleton]
  have hiff : ∀ σ : Equiv.Perm S,
      (External.King2004.IsPairing σ ∧ External.King2004.Makes v σ w) ↔
        (IsPairing σ ∧ configurationMatrix v σ = A) := by
    intro σ
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ⟨fun i j hij => ?_, fun i => ?_⟩⟩
    · funext i j
      by_cases hij : i = j
      · subst hij
        rw [← hdiag]
        exact h.2 i
      · rw [← hoff i j hij]
        exact h.1 i j hij
    · rw [hoff i j hij, ← h]
      rfl
    · rw [hdiag, ← h]
      rfl
  have h := External.King2004.card_pairings_makes v w hsymm hdeg
  have hoff' : ∏ i, ∏ j with i < j, (w i j).factorial = ∏ i, ∏ j with i < j, (A i j).factorial :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj => by
      rw [hoff i j (mem_filter.1 hj).2.ne]
  have hdf : ∏ i, ((w i i).factorial * 2 ^ w i i) = ∏ i, (A i i).doubleFactorial :=
    prod_congr rfl fun i _ => by rw [← hdiag i, Nat.doubleFactorial_two_mul, mul_comm]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), hoff', hdf] at h
  exact h

omit [DecidableEq V] in
/-- The degree of a vertex of a simple graph is the sum of its row of the adjacency matrix. -/
private lemma conf_sum_simpleAdj (G : SimpleGraph V) (i : V) :
    ∑ j, simpleAdj G i j = Nat.card (G.neighborSet i) := by
  classical
  simp only [simpleAdj]
  rw [sum_boole, Nat.cast_id, conf_card_filter]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The adjacency matrix of a simple graph is that of a multigraph. -/
private lemma conf_isMultigraph_simpleAdj (G : SimpleGraph V) : IsMultigraph (simpleAdj G) :=
  ⟨fun i j => by
    by_cases h : G.Adj i j
    · simp [simpleAdj, h, G.adj_symm h]
    · have h' : ¬ G.Adj j i := fun h' => h (G.adj_symm h')
      simp [simpleAdj, h, h'], fun i => by simp [simpleAdj]⟩

omit [Fintype V] in
/-- The adjacency matrix of a simple graph has entries `0` and `1`, and zero diagonal. -/
private lemma conf_simpleAdj_le (G : SimpleGraph V) (i j : V) :
    simpleAdj G i j ≤ if i = j then 0 else 1 := by
  by_cases h : i = j
  · subst h
    simp [simpleAdj]
  · simp only [simpleAdj, h, ite_false]
    split_ifs <;> omega

/-- Every simple graph with degrees `k` comes from `∏_i k_i!` configurations
(`claim:config_simple_fiber`, Sec. V). -/
theorem config_simple_fiber (v : S → V) (G : SimpleGraph V)
    (hdeg : ∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = simpleAdj G} =
      ∏ i, (halfEdgeDegree v i).factorial := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have h := king_mfact v (conf_isMultigraph_simpleAdj G) fun i => by
    rw [conf_sum_simpleAdj, hdeg]
  have h1 : ∏ i, ∏ j with i < j, (simpleAdj G i j).factorial = 1 :=
    prod_eq_one fun i _ => prod_eq_one fun j _ => by
      simp only [simpleAdj]
      split_ifs <;> rfl
  have h2 : ∏ i, (simpleAdj G i i).doubleFactorial = 1 :=
    prod_eq_one fun i _ => by simp [simpleAdj]
  rw [h1, h2, mul_one, mul_one] at h
  exact h

/-- Rejecting the configurations that are not simple graphs samples the simple graphs uniformly
(`claim:rejection_uniform`, Sec. V): two simple graphs with the same degrees come from equally
many configurations. -/
theorem rejection_uniform (v : S → V) (G G' : SimpleGraph V)
    (hG : ∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i)
    (hG' : ∀ i, Nat.card (G'.neighborSet i) = halfEdgeDegree v i) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = simpleAdj G} =
      Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = simpleAdj G'} := by
  rw [config_simple_fiber v G hG, config_simple_fiber v G' hG']

/-- Counting by the fibers of a map `f` from the elements with property `P` to those with
property `Q`, all fibers of size `n`. -/
private lemma conf_card_fiberwise {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Prop)
    (Q : Y → Prop) (f : X → Y) (hf : ∀ x, P x → Q (f x)) (n : ℕ)
    (hfib : ∀ y, Q y → Nat.card {x // P x ∧ f x = y} = n) :
    Nat.card {x // P x} = Nat.card {y // Q y} * n := by
  classical
  rw [← conf_card_filter, ← conf_card_filter,
    card_eq_sum_card_fiberwise (f := f) (t := {y | Q y}) fun x hx => by
      simpa using hf x (by simpa using hx)]
  have hfib' : ∀ y ∈ ({y | Q y} : Finset Y), #{x ∈ ({x | P x} : Finset X) | f x = y} = n :=
    fun y hy => by
      rw [filter_filter, conf_card_filter]
      exact hfib y (by simpa using hy)
  rw [sum_congr rfl hfib', sum_const, smul_eq_mul]

/-- The simple graph with an edge between `i ≠ j` when the configuration `σ` pairs a half-edge of
`i` with a half-edge of `j`. -/
private noncomputable def conf_graphOf (v : S → V) (σ : Equiv.Perm S) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => 0 < configurationMatrix v σ i j

omit [DecidableEq S] [Fintype V] in
/-- A configuration with at most one edge between distinct vertices and no self-loop makes the
simple graph `conf_graphOf v σ`. -/
private lemma conf_simpleAdj_graphOf (v : S → V) {σ : Equiv.Perm S} (hσ : IsPairing σ)
    (hs : ∀ i j, configurationMatrix v σ i j ≤ if i = j then 0 else 1) :
    simpleAdj (conf_graphOf v σ) = configurationMatrix v σ := by
  funext i j
  have hsymm : configurationMatrix v σ j i = configurationMatrix v σ i j :=
    Equiv.Perm.classPairCount_symm v hσ j i
  have hij := hs i j
  by_cases h : i = j
  · subst h
    have h0 : configurationMatrix v σ i i = 0 := by simpa using hij
    rw [h0]
    simp [simpleAdj, conf_graphOf]
  · simp only [h, ite_false] at hij
    simp only [simpleAdj, conf_graphOf, SimpleGraph.fromRel_adj, ne_eq, h, not_false_eq_true,
      true_and, hsymm, or_self]
    split_ifs <;> omega

omit [DecidableEq S] [Fintype V] in
/-- A configuration that makes the simple graph `G` has `G` as its graph. -/
private lemma conf_graphOf_eq (v : S → V) {σ : Equiv.Perm S} {G : SimpleGraph V}
    (h : configurationMatrix v σ = simpleAdj G) : conf_graphOf v σ = G := by
  have hpos : ∀ i j, 0 < simpleAdj G i j ↔ G.Adj i j := fun i j => by
    by_cases hij : G.Adj i j <;> simp [simpleAdj, hij]
  ext i j
  simp only [conf_graphOf, SimpleGraph.fromRel_adj]
  rw [h, hpos, hpos, G.adj_comm j i, or_self]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

omit [Fintype β] in
/-- The configurations with block counts `e` whose multigraph is simple are, for each simple graph
`G` with degrees `k` and block counts `e`, the `∏_i k_i!` configurations that make `G`
(`config_simple_fiber`): such a configuration makes the simple graph `conf_graphOf v σ`, whose
block counts are those of the configuration. -/
private lemma conf_card_simple (v : S → V) (b : V → β) (e : β → β → ℕ) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧
        (∀ r s, classPairCount (b ∘ v) σ r s = e r s) ∧
        ∀ i j, configurationMatrix v σ i j ≤ (if i = j then 0 else 1)} =
      Nat.card {G : SimpleGraph V // (∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b (simpleAdj G) r s = e r s} * ∏ i, (halfEdgeDegree v i).factorial := by
  refine conf_card_fiberwise _ _ (conf_graphOf v) ?_ _ ?_
  · rintro σ ⟨hσ, hb, hs⟩
    refine ⟨fun i => ?_, fun r s => ?_⟩
    · rw [← conf_sum_simpleAdj, conf_simpleAdj_graphOf v hσ hs]
      exact (conf_isMultigraph v hσ).2 i
    · rw [conf_simpleAdj_graphOf v hσ hs, ← conf_classPairCount_block]
      exact hb r s
  · rintro G ⟨hdeg, hb⟩
    rw [← config_simple_fiber v G hdeg]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ⟨?_, ?_⟩)
    · rintro ⟨⟨hσ, -, hs⟩, hg⟩
      refine ⟨hσ, ?_⟩
      rw [← hg, conf_simpleAdj_graphOf v hσ hs]
    · rintro ⟨hσ, hM⟩
      refine ⟨⟨hσ, fun r s => ?_, fun i j => ?_⟩, conf_graphOf_eq v hM⟩
      · rw [conf_classPairCount_block, hM]
        exact hb r s
      · rw [hM]
        exact conf_simpleAdj_le G i j

/-- `x = (C / P) (x P / C)` for `P > 0` and `x ≤ C`. -/
private lemma conf_omega_algebra (x P C : ℕ) (hP : 0 < P) (hx : x ≤ C) :
    (x : ℝ) = (C : ℝ) / P * (((x * P : ℕ) : ℝ) / C) := by
  rcases Nat.eq_zero_or_pos C with h0 | hpos
  · simp [Nat.le_zero.1 (h0 ▸ hx), h0]
  · have hC : (C : ℝ) ≠ 0 := by positivity
    have hP' : (P : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

omit [Fintype β] in
/-- **Eq. (35)** (`eq:omega_xi`) for simple graphs, in exact form: the number of simple graphs
with degrees `k` and block counts `e` is the number of configurations with block counts `e`
whose multigraph is simple, divided by `∏_i k_i!`; that is, `Ω^c Ξ` with `Ξ` the fraction of
configurations that are simple graphs. -/
theorem equation35_simple (v : S → V) (b : V → β) (e : β → β → ℕ) :
    (Nat.card {G : SimpleGraph V // (∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b (simpleAdj G) r s = e r s} : ℝ) =
      configurationOmega v b e *
        ((Nat.card {σ : Equiv.Perm S // IsPairing σ ∧
            (∀ r s, classPairCount (b ∘ v) σ r s = e r s) ∧
            ∀ i j, configurationMatrix v σ i j ≤ (if i = j then 0 else 1)} : ℝ) /
          configurationCount v b e) := by
  have hle : Nat.card {σ : Equiv.Perm S // IsPairing σ ∧
      (∀ r s, classPairCount (b ∘ v) σ r s = e r s) ∧
      ∀ i j, configurationMatrix v σ i j ≤ (if i = j then 0 else 1)} ≤ configurationCount v b e :=
    Nat.card_le_card_of_injective (fun σ => ⟨σ.1, σ.2.1, σ.2.2.1⟩) fun σ τ h => by
      simpa [Subtype.ext_iff] using h
  have hP : 0 < ∏ i, (halfEdgeDegree v i).factorial := prod_pos fun i _ => Nat.factorial_pos _
  rw [conf_card_simple] at hle
  rw [configurationOmega, conf_card_simple, ← Nat.cast_prod]
  exact conf_omega_algebra _ _ _ hP ((Nat.le_mul_of_pos_right _ hP).trans hle)

/-- Multigraphs are not equiprobable under the configuration model
(`claim:config_multi_not_equi`, Sec. V): with two vertices of degree `2`, the multigraph with a
double edge comes from more configurations (two) than the one with a self-loop at each vertex
(one). -/
theorem config_multi_not_equi :
    Nat.card {σ : Equiv.Perm (Fin 4) // IsPairing σ ∧
        configurationMatrix (fun s : Fin 4 => (if s.val < 2 then 0 else 1 : Fin 2)) σ =
          fun i j => if i = j then 0 else 2} ≠
      Nat.card {σ : Equiv.Perm (Fin 4) // IsPairing σ ∧
        configurationMatrix (fun s : Fin 4 => (if s.val < 2 then 0 else 1 : Fin 2)) σ =
          fun i j => if i = j then 2 else 0} := by
  simp only [Nat.card_eq_fintype_card, IsPairing, configurationMatrix]
  rw [Fintype.card_subtype, Fintype.card_subtype]
  decide

omit [Fintype β] in
/-- The configurations `T` with block counts `e`, sorted by the multigraph `A` they make: each
multigraph with degrees `k` and block counts `e` comes from `∏_i k_i! / (∏_{i < j} A_ij! ∏_i A_ii!!)`
of them (`king_mfact`), so the sum over `T` of `∏_{i < j} A_ij! ∏_i A_ii!!` is the number of these
multigraphs times `∏_i k_i!`; these multigraphs are the images of `T`, so they are at most `#T`. -/
private lemma conf_card_multigraph [LinearOrder V] (v : S → V) (b : V → β) (e : β → β → ℕ)
    (T : Finset (Equiv.Perm S))
    (hT : ∀ σ, σ ∈ T ↔ IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s) :
    ∑ σ ∈ T, (∏ i, ∏ j with i < j, (configurationMatrix v σ i j).factorial) *
        ∏ i, (configurationMatrix v σ i i).doubleFactorial =
      Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ i, ∑ j, A i j = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b A r s = e r s} * ∏ i, (halfEdgeDegree v i).factorial ∧
    Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ i, ∑ j, A i j = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b A r s = e r s} ≤ #T := by
  classical
  set U := T.image (configurationMatrix v) with hU
  have hmemU : ∀ A, A ∈ U ↔ IsMultigraph A ∧ (∀ i, ∑ j, A i j = halfEdgeDegree v i) ∧
      ∀ r s, blockEdges b A r s = e r s := by
    intro A
    rw [mem_image]
    constructor
    · rintro ⟨σ, hσT, rfl⟩
      obtain ⟨hσ, hb⟩ := (hT σ).1 hσT
      exact ⟨(conf_isMultigraph v hσ).1, (conf_isMultigraph v hσ).2, fun r s => by
        rw [← conf_classPairCount_block]
        exact hb r s⟩
    · rintro ⟨hA, hk, hb⟩
      have h := king_mfact v hA hk
      have hpos : 0 < Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = A} := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, zero_mul, zero_mul] at h
        exact (prod_pos fun i _ => Nat.factorial_pos _).ne' h.symm
      obtain ⟨⟨σ, hσ, hM⟩⟩ := (Nat.card_pos_iff.1 hpos).1
      exact ⟨σ, (hT σ).2 ⟨hσ, fun r s => by
        rw [conf_classPairCount_block, hM]
        exact hb r s⟩, hM⟩
  have hcard : Nat.card {A : V → V → ℕ // IsMultigraph A ∧
      (∀ i, ∑ j, A i j = halfEdgeDegree v i) ∧ ∀ r s, blockEdges b A r s = e r s} = #U := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun A => (hmemU A).symm)
  refine ⟨?_, hcard ▸ card_image_le⟩
  have hfib : ∀ A ∈ U, ∑ σ ∈ T with configurationMatrix v σ = A,
      (∏ i, ∏ j with i < j, (A i j).factorial) * ∏ i, (A i i).doubleFactorial =
        ∏ i, (halfEdgeDegree v i).factorial := by
    intro A hA
    obtain ⟨hAm, hk, hb⟩ := (hmemU A).1 hA
    have hc : #{σ ∈ T | configurationMatrix v σ = A} =
        Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = A} := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
      rw [mem_filter, hT]
      exact ⟨fun ⟨⟨hσ, _⟩, hM⟩ => ⟨hσ, hM⟩, fun ⟨hσ, hM⟩ => ⟨⟨hσ, fun r s => by
        rw [conf_classPairCount_block, hM]
        exact hb r s⟩, hM⟩⟩
    rw [sum_const, smul_eq_mul, hc, ← mul_assoc]
    exact king_mfact v hAm hk
  rw [← sum_fiberwise_of_maps_to' (t := U) (fun σ hσ => mem_image_of_mem _ hσ)
    (fun A => (∏ i, ∏ j with i < j, (A i j).factorial) * ∏ i, (A i i).doubleFactorial),
    sum_congr rfl hfib, sum_const, smul_eq_mul, hcard]

open Classical in
/-- **Eq. (35)** (`eq:omega_xi`) for multigraphs, in exact form: the number of multigraphs with
degrees `k` and block counts `e` is `Ω^c Ξ`, with `Ω^c` Eq. (39) and `Ξ` the mean over the
configurations of `∏_{i < j} A_ij! ∏_i A_ii!!`, the correction of Sec. V C. -/
theorem equation35_multigraph [LinearOrder V] (v : S → V) (b : V → β) (e : β → β → ℕ) :
    (Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ i, ∑ j, A i j = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b A r s = e r s} : ℝ) =
      configurationOmega v b e *
        ((∑ σ ∈ univ.filter (fun σ : Equiv.Perm S =>
            IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s),
            ((∏ i, ∏ j with i < j, (configurationMatrix v σ i j).factorial) *
              ∏ i, (configurationMatrix v σ i i).doubleFactorial : ℝ)) /
          configurationCount v b e) := by
  obtain ⟨hsum, hle⟩ := conf_card_multigraph v b e
    (univ.filter fun σ : Equiv.Perm S => IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s)
    fun σ => by simp only [mem_filter, mem_univ, true_and]
  rw [conf_card_filter] at hle
  change _ ≤ configurationCount v b e at hle
  have hP : 0 < ∏ i, (halfEdgeDegree v i).factorial := prod_pos fun i _ => Nat.factorial_pos _
  rw [configurationOmega, ← Nat.cast_prod]
  convert conf_omega_algebra _ _ _ hP hle using 3
  rw [← hsum]
  push_cast
  rfl

/-- The right-hand side of Eq. (40):
`-E - ∑_k N_k ln k! - (1/2) ∑_rs e_rs ln (e_rs / (e_r e_s))`. -/
noncomputable def configurationEntropyFormula (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  -((∑ r, ∑ s, (e r s : ℝ)) / 2) - ∑ i, log ((k i).factorial) -
    (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e s t : ℝ)))

/-- Stirling's bounds `n ln n - n ≤ ln n! ≤ n ln n - n + 1 + ln (1 + n)`. -/
private lemma conf_log_factorial_bounds (n : ℕ) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + (1 + log (1 + n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  constructor
  · have h1 := Stirling.le_log_factorial_stirling hn.ne'
    have h3 : 0 ≤ log (2 * π) := log_nonneg (by linarith [two_le_pi])
    linarith
  · -- `n! / (√(2n) (n/e)^n)` decreases from its value `e / √2` at `n = 1`
    have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
      have := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
      simpa [Nat.sub_add_cancel hn] using this
    have hpos : 0 < Stirling.stirlingSeq n := by
      have := Stirling.stirlingSeq'_pos (n - 1)
      rwa [Nat.sub_add_cancel hn] at this
    have hlog := log_le_log hpos hanti
    rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num),
      log_div (by positivity) (exp_pos 1).ne', log_exp,
      log_mul (by norm_num) (by positivity)] at hlog
    have h2 : log (n : ℝ) ≤ log (1 + n) := log_le_log (by positivity) (by linarith)
    nlinarith

/-- The error of Stirling's approximation `ln n! ≈ n ln n - n` is nonnegative. -/
private lemma conf_stirlingError_nonneg (n : ℕ) :
    0 ≤ log (n.factorial : ℝ) - ((n : ℝ) * log n - n) := by
  linarith [(conf_log_factorial_bounds n).1]

/-- The error of Stirling's approximation `ln n! ≈ n ln n - n` is at most `1 + ln (1 + n)`. -/
private lemma conf_stirlingError_le (n : ℕ) :
    log (n.factorial : ℝ) - ((n : ℝ) * log n - n) ≤ 1 + log (1 + n) := by
  linarith [(conf_log_factorial_bounds n).2]

/-- `ln ((∑_s f_s)! / ∏_s f_s!) = ln (∑_s f_s)! - ∑_s ln f_s!`. -/
private lemma conf_log_multinomial {γ : Type*} [Fintype γ] (f : γ → ℕ) :
    log (Nat.multinomial univ f : ℝ) =
      log ((∑ s, f s).factorial : ℝ) - ∑ s, log ((f s).factorial : ℝ) := by
  have h : ((∏ s, (f s).factorial : ℕ) : ℝ) * (Nat.multinomial univ f : ℝ) =
      ((∑ s, f s).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec univ f
  have hp : ∀ s ∈ (univ : Finset γ), ((f s).factorial : ℝ) ≠ 0 := fun s _ => by positivity
  rw [← h, Nat.cast_prod, log_mul (prod_ne_zero_iff.mpr hp)
    (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'), log_prod hp]
  ring

/-- `(2n)! = 2^n n! (2n - 1)!!`. -/
private lemma conf_factorial_two_mul (n : ℕ) :
    (n + n).factorial = 2 ^ n * n.factorial * (n + n - 1).doubleFactorial := by
  rcases n with _ | n
  · rfl
  · rw [show n + 1 + (n + 1) - 1 = 2 * n + 1 by omega, show n + 1 + (n + 1) = 2 * n + 1 + 1 by ring,
      Nat.factorial_eq_mul_doubleFactorial, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      Nat.doubleFactorial_two_mul]

/-- For a symmetric `f`, `∑_{r < s} f_rs = (∑_rs f_rs - ∑_r f_rr) / 2`. -/
private lemma conf_sum_lt_symm [LinearOrder β] (f : β → β → ℝ) (hf : ∀ r s, f r s = f s r) :
    ∑ r, ∑ s with r < s, f r s = (∑ r, ∑ s, f r s - ∑ r, f r r) / 2 := by
  have hsplit : ∀ r s, f r s = (if r < s then f r s else 0) + (if s < r then f s r else 0) +
      (if r = s then f r s else 0) := by
    intro r s
    rcases lt_trichotomy r s with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne', hf r s]
  have hswap : ∑ r, ∑ s with s < r, f s r = ∑ r, ∑ s with r < s, f r s := by
    simp only [sum_filter]
    rw [sum_comm]
  have : ∑ r, ∑ s, f r s = 2 * ∑ r, ∑ s with r < s, f r s + ∑ r, f r r := by
    conv_lhs => rw [sum_congr rfl fun r _ => sum_congr rfl fun s _ => hsplit r s]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_filter]
    rw [hswap]
    ring
  linarith

/-- **Eq. (40)** (`eq:smdh`): `S_c = ln Ω ≅ -E - ∑_k N_k ln k! - (1/2) ∑_rs e_rs ln (e_rs/(e_r e_s))`
(Stirling's `ln x! ≅ x ln x - x`), within
`∑_r (1 + ln (1 + e_r)) + 3 ∑_rs (1 + ln (1 + e_rs))`.

With `θ(n) = ln n! - (n ln n - n) ∈ [0, 1 + ln (1 + n)]` and `e_rr = 2 m_r`, the logarithm of
Eq. (39) minus the right-hand side is exactly
`∑_r θ(e_r) - (1/2) ∑_rs θ(e_rs) + ∑_r ((1/2) θ(e_rr) - θ(m_r))`, using
`(e_rr - 1)!! = e_rr! / (2^{m_r} m_r!)`, `∑_{r < s} ln e_rs! = (1/2) (∑_rs ln e_rs! - ∑_r ln e_rr!)`
and `∑_rs e_rs ln (e_rs / (e_r e_s)) = ∑_rs e_rs ln e_rs - 2 ∑_r e_r ln e_r`. -/
theorem equation40 [LinearOrder β] (v : S → V) (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    |log (configurationOmega v b e) - configurationEntropyFormula (halfEdgeDegree v) e| ≤
      ∑ r, (1 + log (1 + ∑ s, (e r s : ℝ))) + 3 * ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ n, θ n = log (n.factorial : ℝ) - ((n : ℝ) * log n - n) :=
    ⟨_, fun _ => rfl⟩
  have hθ0 : ∀ n, 0 ≤ θ n := fun n => (hθ n).symm ▸ conf_stirlingError_nonneg n
  have hθ1 : ∀ n, θ n ≤ 1 + log (1 + n) := fun n => (hθ n).symm ▸ conf_stirlingError_le n
  choose m hm using fun r => he.2 r
  -- the logarithm of Eq. (39)
  have hmpos : ∀ r, (Nat.multinomial univ (e r) : ℝ) ≠ 0 := fun r =>
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hfpos : ∀ r, ∀ s ∈ ({s | r < s} : Finset β), ((e r s).factorial : ℝ) ≠ 0 :=
    fun r s _ => by positivity
  have hdpos : ∀ r ∈ (univ : Finset β), ((e r r - 1).doubleFactorial : ℝ) ≠ 0 := fun r _ =>
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hcount : log (configurationCount v b e : ℝ) =
      ∑ r, log (Nat.multinomial univ (e r) : ℝ) +
        ∑ r, ∑ s with r < s, log ((e r s).factorial : ℝ) +
        ∑ r, log ((e r r - 1).doubleFactorial : ℝ) := by
    rw [equation39 v b he hrow]
    simp only [Nat.cast_mul, Nat.cast_prod]
    rw [log_mul (mul_ne_zero (prod_ne_zero_iff.mpr fun r _ => hmpos r)
        (prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr (hfpos r)))
        (prod_ne_zero_iff.mpr hdpos),
      log_mul (prod_ne_zero_iff.mpr fun r _ => hmpos r)
        (prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr (hfpos r)),
      log_prod fun r _ => hmpos r, log_prod fun r _ => prod_ne_zero_iff.mpr (hfpos r),
      log_prod hdpos]
    simp only [log_prod (hfpos _)]
  have hpos : (0 : ℝ) < configurationCount v b e := by
    rw [equation39 v b he hrow]
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero
      (prod_ne_zero_iff.mpr fun r _ => (Nat.multinomial_pos _ _).ne')
      (prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr fun s _ => (Nat.factorial_pos _).ne'))
      (prod_ne_zero_iff.mpr fun r _ => (Nat.doubleFactorial_pos _).ne'))
  have hkpos : ∀ i ∈ (univ : Finset V), ((halfEdgeDegree v i).factorial : ℝ) ≠ 0 :=
    fun i _ => by positivity
  have hΩ : log (configurationOmega v b e) =
      log (configurationCount v b e : ℝ) - ∑ i, log ((halfEdgeDegree v i).factorial : ℝ) := by
    rw [configurationOmega, log_div hpos.ne' (prod_ne_zero_iff.mpr hkpos), log_prod hkpos]
  -- each factor
  have hmult : ∑ r, log (Nat.multinomial univ (e r) : ℝ) =
      ∑ r, log ((∑ s, e r s).factorial : ℝ) - ∑ r, ∑ s, log ((e r s).factorial : ℝ) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ => conf_log_multinomial (e r)
  have hlt := conf_sum_lt_symm (fun r s => log ((e r s).factorial : ℝ))
    fun r s => by rw [he.1 r s]
  have hdf : ∑ r, log ((e r r - 1).doubleFactorial : ℝ) =
      ∑ r, log ((e r r).factorial : ℝ) - ∑ r, (m r : ℝ) * log 2 -
        ∑ r, log ((m r).factorial : ℝ) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [hm r, conf_factorial_two_mul]
    push_cast
    rw [log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'),
      log_mul (by positivity) (by positivity), log_pow]
    ring
  -- Stirling's approximation in each term
  have hA : ∑ r, log ((∑ s, e r s).factorial : ℝ) =
      ∑ r, (∑ s, (e r s : ℝ)) * log (∑ s, (e r s : ℝ)) - ∑ r, ∑ s, (e r s : ℝ) +
        ∑ r, θ (∑ s, e r s) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [hθ, Nat.cast_sum]
    ring
  have hB : ∑ r, ∑ s, log ((e r s).factorial : ℝ) =
      ∑ r, ∑ s, (e r s : ℝ) * log (e r s) - ∑ r, ∑ s, (e r s : ℝ) + ∑ r, ∑ s, θ (e r s) := by
    have : ∀ r s, log ((e r s).factorial : ℝ) = (e r s : ℝ) * log (e r s) - e r s + θ (e r s) :=
      fun r s => by rw [hθ]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib]
  have hC : ∑ r, log ((e r r).factorial : ℝ) - ∑ r, (m r : ℝ) * log 2 -
      ∑ r, log ((m r).factorial : ℝ) = (1 / 2) * ∑ r, log ((e r r).factorial : ℝ) +
        (1 / 2) * ∑ r, θ (e r r) - ∑ r, θ (m r) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [hθ, hθ, hm r]
    push_cast
    rcases eq_or_ne (m r) 0 with h0 | h0
    · simp [h0]
    · rw [show (m r : ℝ) + m r = 2 * m r by ring,
        log_mul two_ne_zero (Nat.cast_ne_zero.mpr h0)]
      ring
  -- the last term of Eq. (40)
  have hRpos : ∀ r s, 0 < e r s → 0 < ∑ t, (e r t : ℝ) := fun r s h =>
    lt_of_lt_of_le (by exact_mod_cast h)
      (single_le_sum (f := fun t => (e r t : ℝ)) (fun t _ => by positivity) (mem_univ s))
  have hK : ∑ r, ∑ s, (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e s t : ℝ))) =
      ∑ r, ∑ s, (e r s : ℝ) * log (e r s) -
        2 * ∑ r, (∑ t, (e r t : ℝ)) * log (∑ t, (e r t : ℝ)) := by
    have hterm : ∀ r s,
        (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e s t : ℝ))) =
          (e r s : ℝ) * log (e r s) - (e r s : ℝ) * log (∑ t, (e r t : ℝ)) -
            (e s r : ℝ) * log (∑ t, (e s t : ℝ)) := by
      intro r s
      rcases Nat.eq_zero_or_pos (e r s) with h0 | hp
      · have h0' : e s r = 0 := by rw [← he.1 r s, h0]
        simp [h0, h0']
      · have h1 := hRpos r s hp
        have h2 := hRpos s r (he.1 r s ▸ hp)
        rw [log_div (by positivity) (by positivity), log_mul h1.ne' h2.ne', ← he.1 r s]
        ring
    have h2 : ∑ r, ∑ s, (e r s : ℝ) * log (∑ t, (e r t : ℝ)) =
        ∑ r, (∑ t, (e r t : ℝ)) * log (∑ t, (e r t : ℝ)) := by
      simp only [← sum_mul]
    have h3 : ∑ r, ∑ s, (e s r : ℝ) * log (∑ t, (e s t : ℝ)) =
        ∑ r, (∑ t, (e r t : ℝ)) * log (∑ t, (e r t : ℝ)) := by
      rw [sum_comm]
      simp only [← sum_mul]
    simp only [hterm, sum_sub_distrib]
    rw [h2, h3]
    ring
  -- the difference is the sum of the errors of Stirling's approximation
  have hdiff : log (configurationOmega v b e) -
      configurationEntropyFormula (halfEdgeDegree v) e =
        ∑ r, θ (∑ s, e r s) - (1 / 2) * ∑ r, ∑ s, θ (e r s) +
          ((1 / 2) * ∑ r, θ (e r r) - ∑ r, θ (m r)) := by
    rw [configurationEntropyFormula, hΩ, hcount, hmult, hlt, hdf, hA, hB, hK]
    linear_combination hC
  -- the bounds
  have hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 + log (1 + x) := fun x hx => by
    have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x); linarith
  have hG2 : 0 ≤ ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) :=
    sum_nonneg fun r _ => sum_nonneg fun s _ => hg _ (by positivity)
  have hdiag : ∑ r, (1 + log (1 + (e r r : ℝ))) ≤ ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) :=
    sum_le_sum fun r _ => single_le_sum (f := fun s => 1 + log (1 + (e r s : ℝ)))
      (fun s _ => hg _ (by positivity)) (mem_univ r)
  have hTr : ∑ r, θ (∑ s, e r s) ≤ ∑ r, (1 + log (1 + ∑ s, (e r s : ℝ))) :=
    sum_le_sum fun r _ => by simpa [Nat.cast_sum] using hθ1 (∑ s, e r s)
  have hTe : ∑ r, ∑ s, θ (e r s) ≤ ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) :=
    sum_le_sum fun r _ => sum_le_sum fun s _ => hθ1 _
  have hTd : ∑ r, θ (e r r) ≤ ∑ r, (1 + log (1 + (e r r : ℝ))) :=
    sum_le_sum fun r _ => hθ1 _
  have hTm : ∑ r, θ (m r) ≤ ∑ r, (1 + log (1 + (e r r : ℝ))) := by
    refine sum_le_sum fun r _ => (hθ1 _).trans ?_
    have : (m r : ℝ) ≤ e r r := by rw [hm r]; push_cast; linarith [(m r).cast_nonneg (α := ℝ)]
    have := log_le_log (by positivity) (by linarith : 1 + (m r : ℝ) ≤ 1 + e r r)
    linarith
  have h0r : 0 ≤ ∑ r, θ (∑ s, e r s) := sum_nonneg fun r _ => hθ0 _
  have h0e : 0 ≤ ∑ r, ∑ s, θ (e r s) := sum_nonneg fun r _ => sum_nonneg fun s _ => hθ0 _
  have h0d : 0 ≤ ∑ r, θ (e r r) := sum_nonneg fun r _ => hθ0 _
  have h0m : 0 ≤ ∑ r, θ (m r) := sum_nonneg fun r _ => hθ0 _
  rw [hdiff, abs_le]
  constructor <;> linarith

omit [DecidableEq V] in
/-- **Eq. (41)** (`eq:soft_hard_diff`): with the expected degrees equal to the degrees (refined
blocks `(r, k)`, `k ≤ D`), `S_gsu - S_c = 2E + ∑_k N_k ln k! - ∑_κ N_κ κ ln κ`, `S_gsu` being
Eq. (18) and `S_c` Eq. (40). -/
theorem equation41 (b : V → β) (k : V → ℕ) (D : ℕ) (hD : ∀ i, k i ≤ D) (e : β → β → ℕ) :
    softSimpleSparse (fun d : Fin (D + 1) => (d : ℝ))
        (fun a => (#{i | b i = a.1 ∧ k i = (a.2 : ℕ)} : ℝ)) (fun r s => (e r s : ℝ)) -
      configurationEntropyFormula k e =
        2 * ((∑ r, ∑ s, (e r s : ℝ)) / 2) + ∑ i, log ((k i).factorial) -
          ∑ i, (k i : ℝ) * log (k i) := by
  -- `∑_κ N_κ κ ln κ = ∑_i k_i ln k_i`, `N_κ` the number of vertices of degree `κ`
  let g : V → Fin (D + 1) := fun i => ⟨k i, Nat.lt_succ_of_le (hD i)⟩
  have hN : ∑ d : Fin (D + 1), (∑ r, (#{i | b i = r ∧ k i = (d : ℕ)} : ℝ)) * (d : ℝ) *
      log (d : ℝ) = ∑ i, (k i : ℝ) * log (k i) := by
    rw [← sum_fiberwise_of_maps_to (g := g) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun d _ => ?_
    have hcard : ∑ r, (#{i | b i = r ∧ k i = (d : ℕ)} : ℝ) = #{i | g i = d} := by
      rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := b) (t := univ) fun _ _ => mem_univ _]
      simp only [filter_filter, g, Fin.ext_iff]
      exact congrArg _ (sum_congr rfl fun r _ => by simp only [and_comm])
    have hterm : ∀ i ∈ ({i | g i = d} : Finset V), (k i : ℝ) * log (k i) = d * log d :=
      fun i hi => by
        have : k i = d := congrArg Fin.val (mem_filter.mp hi).2
        rw [this]
    rw [hcard, sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_assoc]
  simp only [softSimpleSparse, configurationEntropyFormula, rowSum]
  rw [hN]
  ring

omit [DecidableEq V] [DecidableEq β] in
/-- The difference (41) disappears for large degrees (`claim:diff_vanishes`): when
`∑_i k_i = 2E` it is `∑_i (ln k_i! - (k_i ln k_i - k_i))`, the error of Stirling's
`ln k! ≈ k ln k - k`, which lies in `[0, ∑_i (1 + ln (1 + k_i))]`. -/
theorem diff_vanishes (k : V → ℕ) (e : β → β → ℕ)
    (hE : ∑ i, (k i : ℝ) = ∑ r, ∑ s, (e r s : ℝ)) :
    2 * ((∑ r, ∑ s, (e r s : ℝ)) / 2) + ∑ i, log ((k i).factorial) -
          ∑ i, (k i : ℝ) * log (k i) =
        ∑ i, (log ((k i).factorial) - ((k i : ℝ) * log (k i) - k i)) ∧
      0 ≤ ∑ i, (log ((k i).factorial) - ((k i : ℝ) * log (k i) - k i)) ∧
      ∑ i, (log ((k i).factorial) - ((k i : ℝ) * log (k i) - k i)) ≤
        ∑ i, (1 + log (1 + (k i : ℝ))) := by
  refine ⟨?_, sum_nonneg fun i _ => conf_stirlingError_nonneg (k i),
    sum_le_sum fun i _ => conf_stirlingError_le (k i)⟩
  rw [sum_sub_distrib, sum_sub_distrib, hE]
  ring

section Directed

variable {Sout Sin : Type*} [Fintype Sout] [Fintype Sin] [DecidableEq Sout] [DecidableEq Sin]

/-- The number of directed configurations (bijections from the out-half-edges to the
in-half-edges) with block counts `e`. -/
noncomputable def directedConfigurationCount (vout : Sout → V) (vin : Sin → V) (b : V → β)
    (e : β → β → ℕ) : ℕ :=
  Nat.card {f : Sout ≃ Sin // ∀ r s, #{x | b (vout x) = r ∧ b (vin (f x)) = s} = e r s}

/-- The maps `g : A → β` such that, among the elements of class `r` under `c`, exactly `e_rs`
are sent to `s`, number `∏_r e_r! / ∏_s e_rs!`: Eq. (37) in each class. -/
theorem conf_card_fun_joint {A : Type*} [Fintype A] [DecidableEq A] (c : A → β) (e : β → β → ℕ)
    (h : ∀ r, ∑ s, e r s = #{x | c x = r}) :
    Nat.card {g : A → β // ∀ r s, #{x | c x = r ∧ g x = s} = e r s} =
      ∏ r, Nat.multinomial univ (e r) := by
  have hsub : ∀ (g : A → β) r s,
      #{t : {x // c x = r} | g t.1 = s} = #{x | c x = r ∧ g x = s} := fun g r s => by
    rw [conf_card_filter, conf_card_filter]
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => c x = r) (g · = s))
  let E : {g : A → β // ∀ r s, #{x | c x = r ∧ g x = s} = e r s} ≃
      ∀ r, {g : {x // c x = r} → β // ∀ s, #{t | g t = s} = e r s} :=
    { toFun := fun g r => ⟨fun t => g.1 t.1, fun s => by rw [hsub, g.2]⟩
      invFun := fun G => ⟨fun x => (G (c x)).1 ⟨x, rfl⟩, fun r s => by
        rw [← hsub, ← (G r).2 s]
        congr 1
        ext ⟨x, hx⟩
        subst hx
        simp⟩
      left_inv := fun g => rfl
      right_inv := fun G => by
        funext r
        ext ⟨x, hx⟩
        subst hx
        rfl }
  rw [Nat.card_congr E, Nat.card_pi]
  refine prod_congr rfl fun r _ => equation37 (e r) ?_
  rw [h r, Fintype.card_subtype]

omit [Fintype V] [DecidableEq V] in
/-- **Eq. (42)** (`eq:confs_dir`), the count: the directed configurations with block counts `e`
number `∏_r (e_r⁺! / ∏_s e_rs!) ∏_s (e_s⁻! / ∏_r e_rs!) ∏_rs e_rs!`, the out-half-edges and the
in-half-edges of each block being assigned to blocks (the paper's `∏_r Ω_r`) and then paired
(`Ω_rr = e_rr!`). -/
theorem equation42 (vout : Sout → V) (vin : Sin → V) (b : V → β) {e : β → β → ℕ}
    (hout : ∀ r, ∑ s, e r s = #{x | b (vout x) = r})
    (hin : ∀ s, ∑ r, e r s = #{x | b (vin x) = s}) :
    directedConfigurationCount vout vin b e =
      (∏ r, Nat.multinomial univ (e r)) * (∏ s, Nat.multinomial univ (fun r => e r s)) *
        ∏ r, ∏ s, (e r s).factorial := by
  -- the block of the target of each out-half-edge, and of the source of each in-half-edge
  let G := {g : Sout → β // ∀ r s, #{x | b (vout x) = r ∧ g x = s} = e r s}
  let H := {h : Sin → β // ∀ s r, #{y | b (vin y) = s ∧ h y = r} = e r s}
  let Φ : {f : Sout ≃ Sin // ∀ r s, #{x | b (vout x) = r ∧ b (vin (f x)) = s} = e r s} → G × H :=
    fun f => (⟨fun x => b (vin (f.1 x)), f.2⟩, ⟨fun y => b (vout (f.1.symm y)), fun s r => by
      rw [← f.2 r s]
      exact card_equiv f.1.symm fun y => by simp [and_comm]⟩)
  -- given the blocks, a configuration pairs the `e_rs` out-half-edges of block `r` sent to `s`
  -- with the `e_rs` in-half-edges of block `s` coming from `r`
  have hfiber : ∀ gh : G × H, Nat.card {f // Φ f = gh} = ∏ r, ∏ s, (e r s).factorial := by
    rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    let E : {f // Φ f = (⟨g, hg⟩, ⟨h, hh⟩)} ≃
        {f : Sout ≃ Sin // ∀ x, (h (f x), b (vin (f x))) = (b (vout x), g x)} :=
      { toFun := fun f => ⟨f.1.1, fun x => by
          have h1 := congrArg (fun p => p.1.1 x) f.2
          have h2 := congrArg (fun p => p.2.1 (f.1.1 x)) f.2
          simp only [Φ, Equiv.symm_apply_apply] at h1 h2
          rw [← h1, ← h2]⟩
        invFun := fun f => ⟨⟨f.1, fun r s => by
            rw [← hg r s]
            congr 1
            ext x
            simp [(Prod.mk_inj.mp (f.2 x)).2]⟩, by
          have hf := fun x => Prod.mk_inj.mp (f.2 x)
          refine Prod.ext (Subtype.ext (funext fun x => (hf x).2)) (Subtype.ext (funext fun y => ?_))
          simpa using ((hf (f.1.symm y)).1).symm⟩
        left_inv := fun f => rfl
        right_inv := fun f => rfl }
    rw [Nat.card_congr E, conf_card_equiv_fiber (fun x => (b (vout x), g x))
      (fun y => (h y, b (vin y))) fun p => ?_, Fintype.prod_prod_type]
    · refine prod_congr rfl fun r _ => prod_congr rfl fun s _ => ?_
      rw [← conf_card_filter, ← hg r s]
      simp [Prod.ext_iff]
    · obtain ⟨r, s⟩ := p
      rw [← conf_card_filter, ← conf_card_filter]
      trans e r s
      · rw [← hg r s]; simp [Prod.ext_iff]
      · rw [← hh s r]; simp [Prod.ext_iff, and_comm]
  have hG : Nat.card G = ∏ r, Nat.multinomial univ (e r) :=
    conf_card_fun_joint (fun x => b (vout x)) e hout
  have hH : Nat.card H = ∏ s, Nat.multinomial univ (fun r => e r s) :=
    conf_card_fun_joint (fun y => b (vin y)) (fun s r => e r s) hin
  rw [directedConfigurationCount, ← Nat.card_congr (Equiv.sigmaFiberEquiv Φ), Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_prod,
    hG, hH]

/-- The right-hand side of Eq. (43). -/
noncomputable def directedConfigurationEntropyFormula (kout kin : V → ℕ) (e : β → β → ℕ) : ℝ :=
  -(∑ r, ∑ s, (e r s : ℝ)) - ∑ i, log ((kout i).factorial) - ∑ i, log ((kin i).factorial) -
    ∑ r, ∑ s, (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e t s : ℝ)))

/-- **Eq. (43)** (`eq:scd`): `S_cd = ln (Ω / ∏ k⁺! ∏ k⁻!) ≅ (43)` within
`∑_r (1 + ln (1 + e_r⁺)) + ∑_s (1 + ln (1 + e_s⁻)) + 2 ∑_rs (1 + ln (1 + e_rs))`.

With `θ(n) = ln n! - (n ln n - n) ∈ [0, 1 + ln (1 + n)]`, the logarithm of Eq. (42) divided by
`∏ k⁺! ∏ k⁻!`, minus the right-hand side, is exactly `∑_r θ(e_r⁺) + ∑_s θ(e_s⁻) - ∑_rs θ(e_rs)`,
using `∑_rs e_rs ln (e_rs / (e_r⁺ e_s⁻)) = ∑_rs e_rs ln e_rs - ∑_r e_r⁺ ln e_r⁺ - ∑_s e_s⁻ ln e_s⁻`. -/
theorem equation43 (vout : Sout → V) (vin : Sin → V) (b : V → β) {e : β → β → ℕ}
    (hout : ∀ r, ∑ s, e r s = #{x | b (vout x) = r})
    (hin : ∀ s, ∑ r, e r s = #{x | b (vin x) = s}) :
    |log (directedConfigurationCount vout vin b e /
          ((∏ i, ((#{x | vout x = i}).factorial : ℝ)) * ∏ i, ((#{x | vin x = i}).factorial : ℝ))) -
        directedConfigurationEntropyFormula (fun i => #{x | vout x = i})
          (fun i => #{x | vin x = i}) e| ≤
      ∑ r, (1 + log (1 + ∑ s, (e r s : ℝ))) + ∑ s, (1 + log (1 + ∑ r, (e r s : ℝ))) +
        2 * ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ n, θ n = log (n.factorial : ℝ) - ((n : ℝ) * log n - n) :=
    ⟨_, fun _ => rfl⟩
  have hθ0 : ∀ n, 0 ≤ θ n := fun n => (hθ n).symm ▸ conf_stirlingError_nonneg n
  have hθ1 : ∀ n, θ n ≤ 1 + log (1 + n) := fun n => (hθ n).symm ▸ conf_stirlingError_le n
  -- the logarithm of Eq. (42)
  have hmpos : ∀ r, (Nat.multinomial univ (e r) : ℝ) ≠ 0 := fun r =>
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hmpos' : ∀ s, (Nat.multinomial univ (fun r => e r s) : ℝ) ≠ 0 := fun s =>
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hfpos : ∀ r, ∀ s ∈ (univ : Finset β), ((e r s).factorial : ℝ) ≠ 0 :=
    fun r s _ => by positivity
  have hcount : log (directedConfigurationCount vout vin b e : ℝ) =
      ∑ r, log (Nat.multinomial univ (e r) : ℝ) +
        ∑ s, log (Nat.multinomial univ (fun r => e r s) : ℝ) +
        ∑ r, ∑ s, log ((e r s).factorial : ℝ) := by
    rw [equation42 vout vin b hout hin]
    simp only [Nat.cast_mul, Nat.cast_prod]
    rw [log_mul (mul_ne_zero (prod_ne_zero_iff.mpr fun r _ => hmpos r)
        (prod_ne_zero_iff.mpr fun s _ => hmpos' s))
        (prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr (hfpos r)),
      log_mul (prod_ne_zero_iff.mpr fun r _ => hmpos r)
        (prod_ne_zero_iff.mpr fun s _ => hmpos' s),
      log_prod fun r _ => hmpos r, log_prod fun s _ => hmpos' s,
      log_prod fun r _ => prod_ne_zero_iff.mpr (hfpos r)]
    simp only [log_prod (hfpos _)]
  have hpos : (0 : ℝ) < directedConfigurationCount vout vin b e := by
    rw [equation42 vout vin b hout hin]
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero
      (prod_ne_zero_iff.mpr fun r _ => (Nat.multinomial_pos _ _).ne')
      (prod_ne_zero_iff.mpr fun s _ => (Nat.multinomial_pos _ _).ne'))
      (prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr fun s _ => (Nat.factorial_pos _).ne'))
  have hkout : ∀ i ∈ (univ : Finset V), ((#{x | vout x = i}).factorial : ℝ) ≠ 0 :=
    fun i _ => by positivity
  have hkin : ∀ i ∈ (univ : Finset V), ((#{x | vin x = i}).factorial : ℝ) ≠ 0 :=
    fun i _ => by positivity
  have hΩ : log (directedConfigurationCount vout vin b e /
      ((∏ i, ((#{x | vout x = i}).factorial : ℝ)) * ∏ i, ((#{x | vin x = i}).factorial : ℝ))) =
        log (directedConfigurationCount vout vin b e : ℝ) -
          ∑ i, log ((#{x | vout x = i}).factorial : ℝ) -
          ∑ i, log ((#{x | vin x = i}).factorial : ℝ) := by
    rw [log_div hpos.ne' (mul_ne_zero (prod_ne_zero_iff.mpr hkout) (prod_ne_zero_iff.mpr hkin)),
      log_mul (prod_ne_zero_iff.mpr hkout) (prod_ne_zero_iff.mpr hkin), log_prod hkout,
      log_prod hkin]
    ring
  -- each factor
  have hmult : ∑ r, log (Nat.multinomial univ (e r) : ℝ) =
      ∑ r, log ((∑ s, e r s).factorial : ℝ) - ∑ r, ∑ s, log ((e r s).factorial : ℝ) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ => conf_log_multinomial (e r)
  have hmult' : ∑ s, log (Nat.multinomial univ (fun r => e r s) : ℝ) =
      ∑ s, log ((∑ r, e r s).factorial : ℝ) - ∑ r, ∑ s, log ((e r s).factorial : ℝ) := by
    rw [sum_comm (f := fun r s => log ((e r s).factorial : ℝ)), ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => conf_log_multinomial (fun r => e r s)
  -- Stirling's approximation in each term
  have hA : ∑ r, log ((∑ s, e r s).factorial : ℝ) =
      ∑ r, (∑ s, (e r s : ℝ)) * log (∑ s, (e r s : ℝ)) - ∑ r, ∑ s, (e r s : ℝ) +
        ∑ r, θ (∑ s, e r s) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [hθ, Nat.cast_sum]
    ring
  have hA' : ∑ s, log ((∑ r, e r s).factorial : ℝ) =
      ∑ s, (∑ r, (e r s : ℝ)) * log (∑ r, (e r s : ℝ)) - ∑ r, ∑ s, (e r s : ℝ) +
        ∑ s, θ (∑ r, e r s) := by
    rw [sum_comm (f := fun r s => (e r s : ℝ)), ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [hθ, Nat.cast_sum]
    ring
  have hB : ∑ r, ∑ s, log ((e r s).factorial : ℝ) =
      ∑ r, ∑ s, (e r s : ℝ) * log (e r s) - ∑ r, ∑ s, (e r s : ℝ) + ∑ r, ∑ s, θ (e r s) := by
    have : ∀ r s, log ((e r s).factorial : ℝ) = (e r s : ℝ) * log (e r s) - e r s + θ (e r s) :=
      fun r s => by rw [hθ]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib]
  -- the last term of Eq. (43)
  have hRpos : ∀ r s, 0 < e r s → 0 < ∑ t, (e r t : ℝ) := fun r s h =>
    lt_of_lt_of_le (by exact_mod_cast h)
      (single_le_sum (f := fun t => (e r t : ℝ)) (fun t _ => by positivity) (mem_univ s))
  have hCpos : ∀ r s, 0 < e r s → 0 < ∑ t, (e t s : ℝ) := fun r s h =>
    lt_of_lt_of_le (by exact_mod_cast h)
      (single_le_sum (f := fun t => (e t s : ℝ)) (fun t _ => by positivity) (mem_univ r))
  have hK : ∑ r, ∑ s, (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e t s : ℝ))) =
      ∑ r, ∑ s, (e r s : ℝ) * log (e r s) -
        ∑ r, (∑ t, (e r t : ℝ)) * log (∑ t, (e r t : ℝ)) -
        ∑ s, (∑ t, (e t s : ℝ)) * log (∑ t, (e t s : ℝ)) := by
    have hterm : ∀ r s,
        (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e t s : ℝ))) =
          (e r s : ℝ) * log (e r s) - (e r s : ℝ) * log (∑ t, (e r t : ℝ)) -
            (e r s : ℝ) * log (∑ t, (e t s : ℝ)) := by
      intro r s
      rcases Nat.eq_zero_or_pos (e r s) with h0 | hp
      · simp [h0]
      · rw [log_div (by positivity) (mul_pos (hRpos r s hp) (hCpos r s hp)).ne',
          log_mul (hRpos r s hp).ne' (hCpos r s hp).ne']
        ring
    have h2 : ∑ r, ∑ s, (e r s : ℝ) * log (∑ t, (e r t : ℝ)) =
        ∑ r, (∑ t, (e r t : ℝ)) * log (∑ t, (e r t : ℝ)) := by
      simp only [← sum_mul]
    have h3 : ∑ r, ∑ s, (e r s : ℝ) * log (∑ t, (e t s : ℝ)) =
        ∑ s, (∑ t, (e t s : ℝ)) * log (∑ t, (e t s : ℝ)) := by
      rw [sum_comm]
      simp only [← sum_mul]
    simp only [hterm, sum_sub_distrib]
    rw [h2, h3]
  -- the difference is a combination of the errors of Stirling's approximation
  have hdiff : log (directedConfigurationCount vout vin b e /
      ((∏ i, ((#{x | vout x = i}).factorial : ℝ)) * ∏ i, ((#{x | vin x = i}).factorial : ℝ))) -
        directedConfigurationEntropyFormula (fun i => #{x | vout x = i})
          (fun i => #{x | vin x = i}) e =
        ∑ r, θ (∑ s, e r s) + ∑ s, θ (∑ r, e r s) - ∑ r, ∑ s, θ (e r s) := by
    rw [directedConfigurationEntropyFormula, hΩ, hcount, hmult, hmult', hA, hA', hB, hK]
    ring
  -- the bounds
  have hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 + log (1 + x) := fun x hx => by
    have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x); linarith
  have hTr : ∑ r, θ (∑ s, e r s) ≤ ∑ r, (1 + log (1 + ∑ s, (e r s : ℝ))) :=
    sum_le_sum fun r _ => by simpa [Nat.cast_sum] using hθ1 (∑ s, e r s)
  have hTc : ∑ s, θ (∑ r, e r s) ≤ ∑ s, (1 + log (1 + ∑ r, (e r s : ℝ))) :=
    sum_le_sum fun s _ => by simpa [Nat.cast_sum] using hθ1 (∑ r, e r s)
  have hTe : ∑ r, ∑ s, θ (e r s) ≤ ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) :=
    sum_le_sum fun r _ => sum_le_sum fun s _ => hθ1 _
  have h0r : 0 ≤ ∑ r, θ (∑ s, e r s) := sum_nonneg fun r _ => hθ0 _
  have h0c : 0 ≤ ∑ s, θ (∑ r, e r s) := sum_nonneg fun s _ => hθ0 _
  have h0e : 0 ≤ ∑ r, ∑ s, θ (e r s) := sum_nonneg fun r _ => sum_nonneg fun s _ => hθ0 _
  rw [hdiff, abs_le]
  constructor <;> linarith

end Directed

end Peixoto2012
