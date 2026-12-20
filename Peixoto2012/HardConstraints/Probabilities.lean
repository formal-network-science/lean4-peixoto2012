module

public import Peixoto2012.HardConstraints.Configurations
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sec. V: the probabilities of parallel edges and self-loops

The exact laws behind the heuristic of Sec. V, and their expansions for fixed degrees as the
number of half-edges grows:

* Eq. (36): in a uniformly random pairing of two sets of `n` half-edges, the number of the `a`
  half-edges of `i` paired with the `b` half-edges of `j` is hypergeometric; these laws are not
  independent across vertex pairs;
* Eqs. (46)-(47): the probability that a vertex with `k` of the `e` half-edges of a block has no
  self-loop in a uniformly random pairing; Eq. (51) for directed pairings;
* the law of the number of its self-loops, `P̂`;
* the expansions (48), (49), (52), (56), (57);
* the moments of a binomial number `k'` of half-edges (the paper's `⟨k'⟩`, `⟨k'²⟩`). -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Asymptotics

/-- The hypergeometric law: `C(b, m) C(n - b, a - m) / C(n, a)` for `m ≤ a`, and `0` for
`m > a`. -/
noncomputable def hypergeomProb (n a b m : ℕ) : ℝ :=
  if m ≤ a then (b.choose m * (n - b).choose (a - m) : ℝ) / n.choose a else 0

section law_hypergeom

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A bijection sends `A` onto `S` exactly when the image of `A` is `S`. -/
private lemma law_map_eq_iff (f : X ≃ Y) (A : Finset X) (S : Finset Y) :
    A.map f.toEmbedding = S ↔ ∀ x, x ∈ A ↔ f x ∈ S := by
  constructor
  · rintro rfl x
    simp
  · intro h
    ext y
    rw [mem_map_equiv, h]
    simp

omit [Fintype X] [Fintype Y] [DecidableEq X] in
/-- The elements of `A` sent into `B` are as many as the elements of the image of `A` in `B`. -/
private lemma law_card_map_inter (f : X ≃ Y) (A : Finset X) (B : Finset Y) :
    #(A.map f.toEmbedding ∩ B) = #{x ∈ A | f x ∈ B} := by
  rw [← filter_mem_eq_inter, filter_map, card_map]
  rfl

/-- Two sets of the same size are the images of `A` under equally many bijections: composing
with a permutation of `Y` that sends one set onto the other matches the bijections. -/
private lemma law_card_onto_eq (A : Finset X) {S S' : Finset Y} (h : #S = #S') :
    #{f : X ≃ Y | ∀ x, x ∈ A ↔ f x ∈ S} = #{f : X ≃ Y | ∀ x, x ∈ A ↔ f x ∈ S'} := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm Y, ∀ y, y ∈ S ↔ ρ y ∈ S' := by
    let e : {y // y ∈ S} ≃ {y // y ∈ S'} := Fintype.equivOfCardEq (by simp [h])
    exact ⟨e.extendSubtype, fun y => ⟨fun hy => e.extendSubtype_mem y hy,
      fun hy => by_contra fun hn => e.extendSubtype_not_mem y hn hy⟩⟩
  apply card_nbij' (fun f => f.trans ρ) (fun g => g.trans ρ.symm)
  · intro f hf
    rw [mem_coe, mem_filter] at hf ⊢
    refine ⟨mem_univ _, fun x => ?_⟩
    rw [hf.2 x, hρ]
    rfl
  · intro g hg
    rw [mem_coe, mem_filter] at hg ⊢
    refine ⟨mem_univ _, fun x => ?_⟩
    rw [hg.2 x, hρ]
    simp
  · intro f _
    ext
    simp
  · intro g _
    ext
    simp

/-- The bijections sending `A` onto a given set of `#A` elements number `n! / C(n, #A)`: these
sets number `C(n, #A)`, and each is the image of `A` under equally many of the `n!` bijections. -/
private lemma law_card_onto_mul (hXY : Fintype.card X = Fintype.card Y) (A : Finset X)
    {S : Finset Y} (hS : #S = #A) :
    #{f : X ≃ Y | ∀ x, x ∈ A ↔ f x ∈ S} * (Fintype.card X).choose (#A) =
      (Fintype.card X).factorial := by
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (X ≃ Y)))
    (f := fun f => A.map f.toEmbedding) (t := (univ : Finset Y).powersetCard (#A))
    (fun f _ => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, card_map _⟩))
  rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq hXY)] at hsum
  have hfib : ∀ S' ∈ (univ : Finset Y).powersetCard (#A),
      #{f ∈ (univ : Finset (X ≃ Y)) | A.map f.toEmbedding = S'} =
        #{f : X ≃ Y | ∀ x, x ∈ A ↔ f x ∈ S} := by
    intro S' hS'
    rw [filter_congr fun f _ => law_map_eq_iff f A S']
    exact law_card_onto_eq A ((mem_powersetCard.1 hS').2.trans hS.symm)
  rw [hsum, sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, ← hXY, smul_eq_mul,
    mul_comm]

/-- The sets of `a` elements of `Y` that meet `B` in `m ≤ a` elements number
`C(#B, m) C(n - #B, a - m)`: such a set is its part in `B` and its part outside `B`. -/
private lemma law_card_meet (B : Finset Y) {a m : ℕ} (hm : m ≤ a) :
    #{S ∈ (univ : Finset Y).powersetCard a | #(S ∩ B) = m} =
      (#B).choose m * (Fintype.card Y - #B).choose (a - m) := by
  rw [← card_powersetCard m B, ← card_compl B, ← card_powersetCard (a - m) Bᶜ, ← card_product]
  apply card_nbij' (fun S => (S ∩ B, S \ B)) (fun PQ => PQ.1 ∪ PQ.2)
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hS.2⟩, ⟨fun y hy => ?_, ?_⟩⟩
    · exact mem_compl.2 (Finset.mem_sdiff.1 hy).2
    · show #(S \ B) = a - m
      have := card_sdiff_add_card_inter S B
      omega
  · rintro ⟨P, Q⟩ hPQ
    rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hPQ
    obtain ⟨⟨hPB, hP⟩, ⟨hQB, hQ⟩⟩ := hPQ
    have hdisj : Disjoint P Q :=
      disjoint_of_subset_left hPB (disjoint_of_subset_right hQB disjoint_compl_right)
    have hinter : (P ∪ Q) ∩ B = P := by
      ext y
      have h1 := @hPB y
      have h2 := @hQB y
      simp only [mem_inter, mem_union, mem_compl] at h1 h2 ⊢
      tauto
    rw [mem_coe, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, by rw [card_union_of_disjoint hdisj, hP, hQ]; omega⟩, by
      rw [hinter, hP]⟩
  · intro S _
    ext y
    simp only [mem_union, mem_inter, Finset.mem_sdiff]
    tauto
  · rintro ⟨P, Q⟩ hPQ
    rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hPQ
    obtain ⟨⟨hPB, -⟩, ⟨hQB, -⟩⟩ := hPQ
    ext y
    · have h1 := @hPB y
      have h2 := @hQB y
      simp only [mem_inter, mem_union, mem_compl] at h1 h2 ⊢
      tauto
    · have h1 := @hPB y
      have h2 := @hQB y
      simp only [Finset.mem_sdiff, mem_union, mem_compl] at h1 h2 ⊢
      tauto

end law_hypergeom

/-- **Eq. (36)** (`eq:hypergeom`): for a uniformly random bijection `f` between two sets of `n`
half-edges, the number of the `a` half-edges of `A` sent into the `b` half-edges of `B` is
hypergeometric: `#{f | #(f(A) ∩ B) = m} = C(b, m) C(n - b, a - m) n! / C(n, a)`. -/
theorem equation36 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X = Fintype.card Y) (A : Finset X) (B : Finset Y) (m : ℕ) :
    (#{f : X ≃ Y | #{x ∈ A | f x ∈ B} = m} : ℝ) =
      hypergeomProb (Fintype.card X) (#A) (#B) m * (Fintype.card X).factorial := by
  unfold hypergeomProb
  split_ifs with hm
  · -- the bijections are counted by the image of `A`
    rw [card_eq_sum_card_fiberwise (f := fun f => A.map f.toEmbedding)
      (t := {S ∈ (univ : Finset Y).powersetCard (#A) | #(S ∩ B) = m})]
    · have hfib : ∀ S ∈ {S ∈ (univ : Finset Y).powersetCard (#A) | #(S ∩ B) = m},
          (#{f ∈ {f : X ≃ Y | #{x ∈ A | f x ∈ B} = m} | A.map f.toEmbedding = S} : ℝ) =
            (Fintype.card X).factorial / (Fintype.card X).choose (#A) := by
        intro S hS
        rw [mem_filter, mem_powersetCard] at hS
        rw [filter_filter, filter_congr fun f _ => show (#{x ∈ A | f x ∈ B} = m ∧
            A.map f.toEmbedding = S) ↔ ∀ x, x ∈ A ↔ f x ∈ S from
          ⟨fun h => (law_map_eq_iff f A S).1 h.2, fun h => ⟨by
            rw [← law_card_map_inter, (law_map_eq_iff f A S).2 h, hS.2],
            (law_map_eq_iff f A S).2 h⟩⟩]
        have h := law_card_onto_mul hXY A hS.1.2
        have hc : ((Fintype.card X).choose (#A) : ℝ) ≠ 0 := by
          have : #A ≤ Fintype.card X := card_le_univ A
          exact_mod_cast (Nat.choose_pos this).ne'
        rw [eq_div_iff hc]
        exact_mod_cast h
      rw [Nat.cast_sum, sum_congr rfl hfib, sum_const, law_card_meet B hm, ← hXY, nsmul_eq_mul]
      push_cast
      ring
    · intro f hf
      rw [mem_coe, mem_filter] at hf
      rw [mem_coe, mem_filter, mem_powersetCard, law_card_map_inter]
      exact ⟨⟨subset_univ _, card_map _⟩, hf.2⟩
  · rw [filter_eq_empty_iff.2 fun f _ (h : #{x ∈ A | f x ∈ B} = m) =>
      hm (h ▸ card_filter_le _ _)]
    simp

/-- The laws (36) of different vertex pairs are not independent (`claim:not_independent`): with
four half-edges on each side, vertex `i` owning the half-edges `0, 1` and `i'` the half-edges
`2, 3` of one side, `j` and `j'` likewise on the other, "two edges between `i` and `j`" and "two
edges between `i'` and `j'`" each have probability `4/24`, but both together also have
probability `4/24`, not `(4/24)²`. -/
theorem not_independent :
    #{f : Fin 4 ≃ Fin 4 | #{x ∈ ({0, 1} : Finset (Fin 4)) | f x ∈ ({0, 1} : Finset (Fin 4))} = 2} *
        #{f : Fin 4 ≃ Fin 4 | #{x ∈ ({2, 3} : Finset (Fin 4)) | f x ∈ ({2, 3} : Finset (Fin 4))} = 2} ≠
      #{f : Fin 4 ≃ Fin 4 | #{x ∈ ({0, 1} : Finset (Fin 4)) | f x ∈ ({0, 1} : Finset (Fin 4))} = 2 ∧
          #{x ∈ ({2, 3} : Finset (Fin 4)) | f x ∈ ({2, 3} : Finset (Fin 4))} = 2} *
        Fintype.card (Fin 4 ≃ Fin 4) := by
  decide

/-- `P_nl`, Eq. (47): `(e - k)! (e - 2k - 1)!! / ((e - 2k)! (e - 1)!!)`. -/
noncomputable def noLoopProb (e k : ℕ) : ℝ :=
  ((e - k).factorial * (e - 2 * k - 1).doubleFactorial : ℝ) /
    ((e - 2 * k).factorial * (e - 1).doubleFactorial)

section law_pairings

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The involutions of `T` whose moved points are exactly the elements of `U`: the pairings of
`U`, extended by the identity outside `U`. -/
private def law_pairOn (U : Finset T) : Finset (Equiv.Perm T) :=
  {σ | (∀ z, σ (σ z) = z) ∧ ∀ z, (σ z ≠ z ↔ z ∈ U)}

private lemma law_mem_pairOn {U : Finset T} {σ : Equiv.Perm T} :
    σ ∈ law_pairOn U ↔ (∀ z, σ (σ z) = z) ∧ ∀ z, (σ z ≠ z ↔ z ∈ U) := by
  simp [law_pairOn]

/-- Two permutations related by the removal of the pair `{x, y}`: `σ` pairs `x` with `y` and
agrees with `τ` elsewhere, while `τ` fixes `x` and `y`. Then `σ` is a pairing of `U` exactly
when `τ` is a pairing of `U \ {x, y}`. -/
private lemma law_mem_pairOn_iff {U : Finset T} {x y : T} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) {σ τ : Equiv.Perm T} (h1 : σ x = y) (h2 : σ y = x) (h3 : τ x = x)
    (h4 : τ y = y) (h5 : ∀ z, z ≠ x → z ≠ y → τ z = σ z ∧ σ z ≠ x ∧ σ z ≠ y) :
    σ ∈ law_pairOn U ↔ τ ∈ law_pairOn (U \ {x, y}) := by
  have key : ∀ z, (σ (σ z) = z ↔ τ (τ z) = z) ∧
      ((σ z ≠ z ↔ z ∈ U) ↔ (τ z ≠ z ↔ z ∈ U \ {x, y})) := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [h1, h2, h3, hx, hxy, Ne.symm hxy]
    by_cases hzy : z = y
    · subst hzy; simp [h1, h2, h4, hy, hxy, Ne.symm hxy]
    obtain ⟨e1, e2, e3⟩ := h5 z hzx hzy
    obtain ⟨f1, -, -⟩ := h5 (σ z) e2 e3
    simp [e1, ← f1, hzx, hzy]
  simp only [law_mem_pairOn]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun z => (key z).1.1 (a z), fun z => (key z).2.1 (b z)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun z => (key z).1.2 (a z), fun z => (key z).2.2 (b z)⟩

/-- Removing the pair `{x, y}` from the pairings of `U` that pair `x` with `y`: the map
`σ ↦ swap x y * σ` is a bijection onto the pairings of `U \ {x, y}`, transporting `Q` to `Q'`. -/
private lemma law_card_fiber {U : Finset T} {x y : T} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (Q Q' : Equiv.Perm T → Prop) [DecidablePred Q] [DecidablePred Q']
    (hQ : ∀ σ τ : Equiv.Perm T, σ ∈ law_pairOn U → τ ∈ law_pairOn (U \ {x, y}) →
      σ x = y → σ y = x → τ x = x → τ y = y →
      (∀ z, z ≠ x → z ≠ y → τ z = σ z ∧ σ z ≠ x ∧ σ z ≠ y) → (Q σ ↔ Q' τ)) :
    #{σ ∈ law_pairOn U | σ x = y ∧ Q σ} = #{τ ∈ law_pairOn (U \ {x, y}) | Q' τ} := by
  have rel1 : ∀ σ : Equiv.Perm T, σ x = y → σ y = x →
      (Equiv.swap x y * σ) x = x ∧ (Equiv.swap x y * σ) y = y ∧
      ∀ z, z ≠ x → z ≠ y → (Equiv.swap x y * σ) z = σ z ∧ σ z ≠ x ∧ σ z ≠ y := by
    intro σ h1 h2
    refine ⟨by simp [h1], by simp [h2], fun z hzx hzy => ?_⟩
    have e2 : σ z ≠ x := fun h => hzy (σ.injective (h.trans h2.symm))
    have e3 : σ z ≠ y := fun h => hzx (σ.injective (h.trans h1.symm))
    exact ⟨by simp [Equiv.swap_apply_of_ne_of_ne e2 e3], e2, e3⟩
  have rel2 : ∀ τ : Equiv.Perm T, τ x = x → τ y = y →
      (Equiv.swap x y * τ) x = y ∧ (Equiv.swap x y * τ) y = x ∧
      ∀ z, z ≠ x → z ≠ y → τ z = (Equiv.swap x y * τ) z ∧ (Equiv.swap x y * τ) z ≠ x ∧
        (Equiv.swap x y * τ) z ≠ y := by
    intro τ h3 h4
    refine ⟨by simp [h3], by simp [h4], fun z hzx hzy => ?_⟩
    have e2 : τ z ≠ x := fun h => hzx (τ.injective (h.trans h3.symm))
    have e3 : τ z ≠ y := fun h => hzy (τ.injective (h.trans h4.symm))
    simp [Equiv.swap_apply_of_ne_of_ne e2 e3, e2, e3]
  apply card_nbij' (Equiv.swap x y * ·) (Equiv.swap x y * ·)
  · intro σ hσ
    simp only [coe_filter] at hσ ⊢
    obtain ⟨hσ, h1, hq⟩ := hσ
    have h2 : σ y = x := by rw [← h1]; exact (law_mem_pairOn.1 hσ).1 x
    obtain ⟨r3, r4, r5⟩ := rel1 σ h1 h2
    have hτ := (law_mem_pairOn_iff hx hy hxy h1 h2 r3 r4 r5).1 hσ
    exact ⟨hτ, (hQ _ _ hσ hτ h1 h2 r3 r4 r5).1 hq⟩
  · intro τ hτ
    simp only [coe_filter] at hτ ⊢
    obtain ⟨hτ, hq⟩ := hτ
    have h3 : τ x = x := by
      by_contra h; have := ((law_mem_pairOn.1 hτ).2 x).1 h; simp at this
    have h4 : τ y = y := by
      by_contra h; have := ((law_mem_pairOn.1 hτ).2 y).1 h; simp at this
    obtain ⟨r1, r2, r5⟩ := rel2 τ h3 h4
    have hσ := (law_mem_pairOn_iff hx hy hxy r1 r2 h3 h4 r5).2 hτ
    exact ⟨hσ, r1, (hQ _ _ hσ hτ r1 r2 h3 h4 r5).2 hq⟩
  · intro σ _; simp
  · intro τ _; simp

/-- Splitting the pairings of `U` satisfying `Q` by the partner of `x`. -/
private lemma law_card_split {U : Finset T} {x : T} (t : Finset T) (Q : Equiv.Perm T → Prop)
    [DecidablePred Q] (ht : ∀ σ ∈ law_pairOn U, Q σ → σ x ∈ t) :
    #{σ ∈ law_pairOn U | Q σ} = ∑ y ∈ t, #{σ ∈ law_pairOn U | σ x = y ∧ Q σ} := by
  rw [card_eq_sum_card_fiberwise (f := fun σ => σ x) (t := t)]
  · refine sum_congr rfl fun y _ => ?_
    rw [filter_filter]
    congr 1
    exact filter_congr fun σ _ => and_comm
  · intro σ hσ
    simp only [coe_filter] at hσ
    exact ht σ hσ.1 hσ.2

/-- In a pairing of `U`, the partner of an element of `U` is another element of `U`. -/
private lemma law_partner_mem {U : Finset T} {σ : Equiv.Perm T} (hσ : σ ∈ law_pairOn U) {x : T}
    (hx : x ∈ U) : σ x ∈ U.erase x := by
  obtain ⟨h1, h2⟩ := law_mem_pairOn.1 hσ
  have hne : σ x ≠ x := (h2 x).2 hx
  refine mem_erase.2 ⟨hne, (h2 (σ x)).1 ?_⟩
  rw [h1]; exact hne.symm

omit [Fintype T] in
/-- Removing a pair from `U` leaves `#U - 2` elements. -/
private lemma law_card_sdiff_pair {U : Finset T} {x y : T} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) : #(U \ {x, y}) = #U - 2 := by
  rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.2 hy)), card_pair hxy]

/-- `(2(j + 1) - 1)!! = (2j + 1) (2j - 1)!!`. -/
private lemma law_oddDF_succ (j : ℕ) :
    (2 * (j + 1) - 1).doubleFactorial = (2 * j + 1) * (2 * j - 1).doubleFactorial := by
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_one]

/-- The pairings of a set of `2n` elements number `(2n - 1)!!`, by pairing one element after the
other. -/
private lemma law_card_pairOn : ∀ (n : ℕ) (U : Finset T), #U = 2 * n →
    #(law_pairOn U) = (2 * n - 1).doubleFactorial
  | 0, U, hU => by
    rw [mul_zero, card_eq_zero] at hU
    subst hU
    have : law_pairOn (∅ : Finset T) = {1} := by
      ext σ
      simp only [law_mem_pairOn, notMem_empty, iff_false, not_not, mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact Equiv.ext h
      · rintro rfl; simp
    simp [this]
  | n + 1, U, hU => by
    obtain ⟨x, hx⟩ : U.Nonempty := by rw [← card_pos]; omega
    have h := law_card_split (U := U) (x := x) (U.erase x) (fun _ => True)
      (fun σ hσ _ => law_partner_mem hσ hx)
    simp only [filter_true] at h
    rw [h]
    have hfib : ∀ y ∈ U.erase x,
        #{σ ∈ law_pairOn U | σ x = y ∧ True} = (2 * n - 1).doubleFactorial := by
      intro y hy
      obtain ⟨hyx, hyU⟩ := mem_erase.1 hy
      rw [law_card_fiber hx hyU (Ne.symm hyx) (fun _ => True) (fun _ => True)
        (fun _ _ _ _ _ _ _ _ _ => Iff.rfl), filter_true]
      exact law_card_pairOn n _ (by rw [law_card_sdiff_pair hx hyU (Ne.symm hyx), hU]; omega)
    rw [sum_congr rfl hfib, sum_const, card_erase_of_mem hx, hU, smul_eq_mul, law_oddDF_succ]
    congr 1

/-- The pairings of `U` with no pair inside `K` (`K ⊆ U`, `#U` even, `2 #K ≤ #U`): the elements
of `K` are paired one after the other, the first with one of the `#U - #K` elements outside `K`,
the next with one of the `#U - #K - 1` remaining ones, and so on, and the `#U - 2 #K` elements left
are paired arbitrarily. -/
private lemma law_card_noLoop : ∀ (k : ℕ) (U K : Finset T), K ⊆ U → #K = k → Even #U →
    2 * k ≤ #U →
    #{σ ∈ law_pairOn U | ∀ z ∈ K, σ z ∉ K} =
      (#U - k).descFactorial k * (#U - 2 * k - 1).doubleFactorial
  | 0, U, K, _, hK, hU, _ => by
    rw [card_eq_zero] at hK
    subst hK
    obtain ⟨n, hn⟩ := hU
    simp only [notMem_empty, not_false_eq_true, implies_true, filter_true, Nat.descFactorial_zero,
      one_mul, mul_zero, Nat.sub_zero]
    rw [law_card_pairOn n U (by omega)]
    congr 1
    omega
  | k + 1, U, K, hKU, hK, hU, hk => by
    obtain ⟨x, hx⟩ : K.Nonempty := by rw [← card_pos]; omega
    have hxU := hKU hx
    rw [law_card_split (x := x) (U \ K) _
      (fun σ hσ hq => Finset.mem_sdiff.2 ⟨(mem_erase.1 (law_partner_mem hσ hxU)).2, hq x hx⟩)]
    have hfib : ∀ y ∈ U \ K, #{σ ∈ law_pairOn U | σ x = y ∧ ∀ z ∈ K, σ z ∉ K} =
        (#U - 2 - k).descFactorial k * (#U - 2 - 2 * k - 1).doubleFactorial := by
      intro y hy
      obtain ⟨hyU, hyK⟩ := Finset.mem_sdiff.1 hy
      have hxy : x ≠ y := fun h => hyK (h ▸ hx)
      rw [law_card_fiber hxU hyU hxy _ (fun τ => ∀ z ∈ K.erase x, τ z ∉ K.erase x)]
      · rw [law_card_noLoop k (U \ {x, y}) (K.erase x) ?_ ?_ ?_ ?_,
          law_card_sdiff_pair hxU hyU hxy]
        · intro z hz
          obtain ⟨hzx, hzK⟩ := mem_erase.1 hz
          have hzy : z ≠ y := fun h => hyK (h ▸ hzK)
          simp [hKU hzK, hzx, hzy]
        · rw [card_erase_of_mem hx, hK]; rfl
        · rw [law_card_sdiff_pair hxU hyU hxy]
          obtain ⟨n, hn⟩ := hU
          exact ⟨n - 1, by omega⟩
        · rw [law_card_sdiff_pair hxU hyU hxy]; omega
      · intro σ τ _ _ h1 _ _ _ h5
        constructor
        · intro hq z hz
          obtain ⟨hzx, hzK⟩ := mem_erase.1 hz
          have hzy : z ≠ y := fun h => hyK (h ▸ hzK)
          rw [(h5 z hzx hzy).1]
          exact fun h => hq z hzK (mem_erase.1 h).2
        · intro hq z hzK
          by_cases hzx : z = x
          · rw [hzx, h1]; exact hyK
          have hzy : z ≠ y := fun h => hyK (h ▸ hzK)
          obtain ⟨e1, e2, -⟩ := h5 z hzx hzy
          intro h
          exact hq z (mem_erase.2 ⟨hzx, hzK⟩) (e1 ▸ mem_erase.2 ⟨e2, h⟩)
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_sdiff_of_subset hKU, hK,
      show #U - (k + 1) = (#U - 2 - k) + 1 by omega, Nat.succ_descFactorial_succ,
      show #U - 2 * (k + 1) - 1 = #U - 2 - 2 * k - 1 by omega, mul_assoc]

/-- The pairings of `U` in which the elements of `K` paired inside `K` are exactly those of `S`
(`S ⊆ K ⊆ U`, `#S = 2j`): the elements of `S` are paired among themselves one after the other, in
`(2j - 1)!!` ways, and the rest is a pairing of `U \ S` with no pair inside `K \ S`. -/
private lemma law_card_loopSet : ∀ (j : ℕ) (U K S : Finset T), K ⊆ U → S ⊆ K → #S = 2 * j →
    #{σ ∈ law_pairOn U | {z ∈ K | σ z ∈ K} = S} =
      (2 * j - 1).doubleFactorial * #{τ ∈ law_pairOn (U \ S) | ∀ z ∈ K \ S, τ z ∉ K \ S}
  | 0, U, K, S, _, _, hS => by
    rw [mul_zero, card_eq_zero] at hS
    subst hS
    simp only [filter_eq_empty_iff, sdiff_empty, mul_zero, Nat.zero_sub, Nat.doubleFactorial,
      one_mul]
  | j + 1, U, K, S, hKU, hSK, hS => by
    obtain ⟨x, hx⟩ : S.Nonempty := by rw [← card_pos]; omega
    have hxK := hSK hx
    have hxU := hKU hxK
    rw [law_card_split (x := x) (S.erase x) _ (fun σ hσ hq => ?_)]
    · have hfib : ∀ y ∈ S.erase x, #{σ ∈ law_pairOn U | σ x = y ∧ {z ∈ K | σ z ∈ K} = S} =
          (2 * j - 1).doubleFactorial *
            #{τ ∈ law_pairOn (U \ S) | ∀ z ∈ K \ S, τ z ∉ K \ S} := by
        intro y hy
        obtain ⟨hyx, hyS⟩ := mem_erase.1 hy
        have hyK := hSK hyS
        have hxy : x ≠ y := Ne.symm hyx
        rw [law_card_fiber hxU (hKU hyK) hxy _
          (fun τ => {z ∈ K \ {x, y} | τ z ∈ K \ {x, y}} = S \ {x, y})]
        · rw [law_card_loopSet j (U \ {x, y}) (K \ {x, y}) (S \ {x, y})
            (sdiff_subset_sdiff hKU le_rfl) (sdiff_subset_sdiff hSK le_rfl) ?_]
          · have e1 : (U \ {x, y}) \ (S \ {x, y}) = U \ S := by
              ext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, hx, hyS]
            have e2 : (K \ {x, y}) \ (S \ {x, y}) = K \ S := by
              ext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, hx, hyS]
            rw [e1, e2]
          · rw [law_card_sdiff_pair hx hyS hxy, hS]; omega
        · intro σ τ _ _ h1 h2 h3 h4 h5
          simp only [Finset.ext_iff, mem_filter, Finset.mem_sdiff, mem_insert, mem_singleton]
          refine forall_congr' fun z => ?_
          by_cases hzx : z = x
          · subst hzx; simp [h1, h3, hyK, hxK, hx]
          by_cases hzy : z = y
          · subst hzy; simp [h2, h4, hyK, hxK, hyS]
          obtain ⟨e1, e2, e3⟩ := h5 z hzx hzy
          simp [e1, e2, e3, hzx, hzy]
      rw [sum_congr rfl hfib, sum_const, card_erase_of_mem hx, hS, smul_eq_mul, ← mul_assoc,
        law_oddDF_succ]
      congr 2
    · have hσx : σ x ∈ K := (mem_filter.1 (hq ▸ hx : x ∈ {z ∈ K | σ z ∈ K})).2
      refine mem_erase.2 ⟨(mem_erase.1 (law_partner_mem hσ hxU)).1, hq ▸ mem_filter.2 ⟨hσx, ?_⟩⟩
      rw [(law_mem_pairOn.1 hσ).1 x]
      exact hxK

/-- The pairings of `U` with exactly `2m` elements of `K` paired inside `K` (`K ⊆ U`, `#U` even,
`2 #K ≤ #U`, `2m ≤ #K`): the `2m` elements are chosen in `C(#K, 2m)` ways and paired among
themselves in `(2m - 1)!!` ways, the other `#K - 2m` elements of `K` are paired with distinct
elements outside `K`, and the rest is paired arbitrarily. -/
private lemma law_card_loops (U K : Finset T) (hKU : K ⊆ U) (hU : Even #U) (hk : 2 * #K ≤ #U)
    (m : ℕ) (hm : 2 * m ≤ #K) :
    #{σ ∈ law_pairOn U | #{z ∈ K | σ z ∈ K} = 2 * m} =
      (#K).choose (2 * m) * (2 * m - 1).doubleFactorial *
        ((#U - #K).descFactorial (#K - 2 * m) * (#U - 2 * #K + 2 * m - 1).doubleFactorial) := by
  rw [card_eq_sum_card_fiberwise (f := fun σ => {z ∈ K | σ z ∈ K}) (t := K.powersetCard (2 * m))]
  · have hfib : ∀ S ∈ K.powersetCard (2 * m),
        #{σ ∈ {σ ∈ law_pairOn U | #{z ∈ K | σ z ∈ K} = 2 * m} | {z ∈ K | σ z ∈ K} = S} =
          (2 * m - 1).doubleFactorial * ((#U - #K).descFactorial (#K - 2 * m) *
            (#U - 2 * #K + 2 * m - 1).doubleFactorial) := by
      intro S hS
      obtain ⟨hSK, hScard⟩ := mem_powersetCard.1 hS
      rw [filter_filter, filter_congr (fun σ _ => show (_ ∧ _) ↔ {z ∈ K | σ z ∈ K} = S from
        ⟨fun h => h.2, fun h => ⟨h ▸ hScard, h⟩⟩), law_card_loopSet m U K S hKU hSK hScard]
      have hUS : #(U \ S) = #U - 2 * m := by rw [card_sdiff_of_subset (hSK.trans hKU), hScard]
      have hKS : #(K \ S) = #K - 2 * m := by rw [card_sdiff_of_subset hSK, hScard]
      rw [law_card_noLoop (#K - 2 * m) (U \ S) (K \ S) (sdiff_subset_sdiff hKU le_rfl) hKS
        (by rw [hUS]; obtain ⟨n, hn⟩ := hU; exact ⟨n - m, by omega⟩) (by rw [hUS]; omega), hUS,
        show #U - 2 * m - (#K - 2 * m) = #U - #K by omega,
        show #U - 2 * m - 2 * (#K - 2 * m) - 1 = #U - 2 * #K + 2 * m - 1 by omega]
    rw [sum_congr rfl hfib, sum_const, card_powersetCard, smul_eq_mul, mul_assoc]
  · intro σ hσ
    simp only [coe_filter] at hσ
    exact mem_coe.2 (mem_powersetCard.2 ⟨filter_subset _ _, hσ.2⟩)

/-- A pairing of `T` is a pairing of all its elements. -/
private lemma law_natCard (Q : Equiv.Perm T → Prop) [DecidablePred Q] :
    Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ Q σ} =
      #{σ ∈ law_pairOn (univ : Finset T) | Q σ} := by
  classical
  rw [Nat.card_eq_fintype_card]
  refine Fintype.card_of_subtype _ fun σ => ?_
  rw [mem_filter, law_mem_pairOn]
  simp only [IsPairing, mem_univ, iff_true, Equiv.Perm.ext_iff, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply]

end law_pairings

/-- **Eq. (47)** (`eq:pnl`): in a uniformly random pairing of `e` half-edges (`e` even), the
probability that none of the `k` half-edges of a vertex (`2k ≤ e`) is paired with another of them
is `P_nl = (e - k)! (e - 2k - 1)!! / ((e - 2k)! (e - 1)!!)`. -/
theorem equation47 {T : Type*} [Fintype T] [DecidableEq T] (hT : Even (Fintype.card T))
    (K : Finset T) (hK : 2 * #K ≤ Fintype.card T) :
    (Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ ∀ x ∈ K, σ x ∉ K} : ℝ) /
        Nat.card {σ : Equiv.Perm T // IsPairing σ} =
      noLoopProb (Fintype.card T) (#K) := by
  rw [equation38_diag hT, law_natCard, law_card_noLoop (#K) univ K (subset_univ K) rfl
    (by rwa [card_univ]) (by rwa [card_univ]), card_univ]
  unfold noLoopProb
  set e := Fintype.card T
  have h1 : (e - 2 * #K).factorial * (e - #K).descFactorial (#K) = (e - #K).factorial := by
    rw [← Nat.factorial_mul_descFactorial (show #K ≤ e - #K by omega),
      show e - #K - #K = e - 2 * #K by omega]
  have h2 : ((e - 2 * #K).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((e - 1).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  rw [← h1]
  simp only [Nat.cast_mul]
  field_simp

/-- `(e - 1)!! = (e - 1)(e - 3) ⋯ (e - 2k + 1) (e - 2k - 1)!!` for `2k ≤ e`. -/
private lemma law_prod_odd (e : ℕ) : ∀ k, 2 * k ≤ e →
    (∏ j ∈ range k, (e - 2 * j - 1)) * (e - 2 * k - 1).doubleFactorial = (e - 1).doubleFactorial
  | 0, _ => by simp
  | k + 1, hk => by
    rw [prod_range_succ, mul_assoc, ← law_prod_odd e k (by omega)]
    congr 1
    rw [show e - 2 * k - 1 = (e - 2 * k - 2) + 1 by omega, Nat.doubleFactorial_add_one,
      show e - 2 * (k + 1) - 1 = e - 2 * k - 2 - 1 by omega]

/-- **Eq. (46)** (`eq:pnl_product`): `P_nl = ((e - k)/(e - 1)) ((e - k - 1)/(e - 3)) ⋯ ((e - 2k + 1)/(e - 2k + 1))`,
the probability that the `k` half-edges, placed one after the other, avoid each other. -/
theorem equation46 {e k : ℕ} (hk : 2 * k ≤ e) :
    noLoopProb e k = ∏ j ∈ range k, ((e - k - j : ℕ) : ℝ) / (e - 2 * j - 1 : ℕ) := by
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
  have h1 : (e - 2 * k).factorial * (e - k).descFactorial k = (e - k).factorial := by
    rw [← Nat.factorial_mul_descFactorial (show k ≤ e - k by omega),
      show e - k - k = e - 2 * k by omega]
  have h2 := law_prod_odd e k hk
  have h3 : ((e - 2 * k - 1).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have h4 : ((∏ j ∈ range k, (e - 2 * j - 1) : ℕ) : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h, zero_mul] at h2
    exact (Nat.doubleFactorial_pos _).ne' h2.symm
  have h5 : ((e - 2 * k).factorial : ℝ) ≠ 0 := by positivity
  unfold noLoopProb
  rw [← h1, ← h2]
  simp only [Nat.cast_mul]
  field_simp

/-- The law of the number of pairs between the first `a` and the next `b` of `2n` half-edges in a
uniformly random pairing of all of them: the number of edges between two vertices of the same block
(the paper uses the hypergeometric law (36) there; see `equation48_diag`). -/
noncomputable def withinPairProb (n a b m : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin (2 * n)) // IsPairing σ ∧
      #{x : Fin (2 * n) | x.val < a ∧ a ≤ (σ x).val ∧ (σ x).val < a + b} = m} : ℝ) /
    (2 * n - 1).doubleFactorial

/-- The mean of `f(K)` for `K` binomial with `k` trials and success probability `p`. -/
noncomputable def binomialMean (f : ℕ → ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), f j * k.choose j * p ^ j * (1 - p) ^ (k - j)

/-- `⟨k'⟩ = k p`: `j C(k, j) = k C(k - 1, j - 1)` and the binomial theorem. -/
private lemma law_binomialMean_id (k : ℕ) (p : ℝ) :
    binomialMean (fun j => j) k p = k * p := by
  unfold binomialMean
  rcases k with _ | n
  · simp
  rw [sum_range_succ']
  have h : ∀ i ∈ range (n + 1), ((i + 1 : ℕ) : ℝ) * ((n + 1).choose (i + 1) : ℕ) * p ^ (i + 1) *
      (1 - p) ^ (n + 1 - (i + 1)) =
        ((n + 1 : ℕ) : ℝ) * p * (p ^ i * (1 - p) ^ (n - i) * n.choose i) := by
    intro i _
    have e1 : ((n + 1 : ℕ) : ℝ) * n.choose i =
        ((n + 1).choose (i + 1) : ℕ) * ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n i
    rw [show n + 1 - (i + 1) = n - i by omega]
    linear_combination (-(p ^ (i + 1) * (1 - p) ^ (n - i))) * e1
  rw [sum_congr rfl h, ← mul_sum, ← add_pow, add_sub_cancel, one_pow]
  simp

/-- `⟨k'(k' - 1)⟩ = k (k - 1) p²`: `j (j - 1) C(k, j) = k (k - 1) C(k - 2, j - 2)` and the
binomial theorem. -/
private lemma law_binomialMean_fall (k : ℕ) (p : ℝ) :
    binomialMean (fun j => j * (j - 1)) k p = k * (k - 1) * p ^ 2 := by
  unfold binomialMean
  rcases k with _ | _ | n
  · simp
  · simp [sum_range_succ]
  rw [sum_range_succ', sum_range_succ']
  have h : ∀ i ∈ range (n + 1), ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
      ((n + 1 + 1).choose (i + 1 + 1) : ℕ) * p ^ (i + 1 + 1) * (1 - p) ^ (n + 1 + 1 - (i + 1 + 1)) =
        ((n + 1 + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) - 1) * p ^ 2 *
          (p ^ i * (1 - p) ^ (n - i) * n.choose i) := by
    intro i _
    have e1 : ((n + 1 + 1 : ℕ) : ℝ) * (n + 1).choose (i + 1) =
        ((n + 1 + 1).choose (i + 1 + 1) : ℕ) * ((i + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) (i + 1)
    have e2 : ((n + 1 : ℕ) : ℝ) * n.choose i =
        ((n + 1).choose (i + 1) : ℕ) * ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n i
    rw [show n + 1 + 1 - (i + 1 + 1) = n - i by omega]
    push_cast at e1 e2 ⊢
    linear_combination (-((i : ℝ) + 1) * (p ^ (i + 2) * (1 - p) ^ (n - i))) * e1 +
      (-((n : ℝ) + 2) * (p ^ (i + 2) * (1 - p) ^ (n - i))) * e2
  rw [sum_congr rfl h, ← mul_sum, ← add_pow, add_sub_cancel, one_pow]
  simp

/-- The moments of the binomial number `k'_i` of half-edges of `i` towards block `s`
(`claim:binomial_k`, Sec. V B): `⟨k'⟩ = k p` and `⟨k'(k' - 1)⟩ = k (k - 1) p²` with
`p = e_rs / e_r`, while `⟨k'²⟩ = k (k - 1) p² + k p`. The paper writes
`⟨k'²⟩ = k (k - 1) p²`; what its computation uses is `⟨k'(k' - 1)⟩`. -/
theorem binomial_k (k : ℕ) (p : ℝ) :
    binomialMean (fun j => j) k p = k * p ∧
      binomialMean (fun j => j * (j - 1)) k p = k * (k - 1) * p ^ 2 ∧
      binomialMean (fun j => j ^ 2) k p = k * (k - 1) * p ^ 2 + k * p := by
  refine ⟨law_binomialMean_id k p, law_binomialMean_fall k p, ?_⟩
  rw [← law_binomialMean_id k p, ← law_binomialMean_fall k p]
  unfold binomialMean
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The value at `m = 0` of the hypergeometric law: `C(e - k⁺, k⁻) / C(e, k⁻)`. -/
theorem hypergeomProb_zero_eq {e kout kin : ℕ} (h : kout + kin ≤ e) :
    hypergeomProb e kout kin 0 = ((e - kout).choose kin : ℝ) / e.choose kin := by
  unfold hypergeomProb
  simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have h1 := Nat.choose_mul (n := e) (k := kin + kout) (s := kin) (Nat.le_add_right _ _)
  have h2 := Nat.choose_mul (n := e) (k := kin + kout) (s := kout) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add] at h2
  have hin : (e.choose kin : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hout : (e.choose kout : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [div_eq_div_iff hout hin]
  exact_mod_cast (by rw [mul_comm, ← h1, h2, mul_comm] :
    (e - kin).choose kout * e.choose kin = (e - kout).choose kin * e.choose kout)

/-- **Eq. (51)** (`eq:pnl_dir`): in a uniformly random bijection of the `e` out-half-edges of a
block to its `e` in-half-edges, a vertex with `k⁺` out-half-edges (`A`) and `k⁻` in-half-edges
(`B`) has no self-loop with probability `C(e - k⁺, k⁻) / C(e, k⁻)`: the hypergeometric law (36) at
`m = 0`. -/
theorem equation51 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X = Fintype.card Y) (A : Finset X) (B : Finset Y)
    (h : #A + #B ≤ Fintype.card X) :
    (#{f : X ≃ Y | #{x ∈ A | f x ∈ B} = 0} : ℝ) / (Fintype.card X).factorial =
      ((Fintype.card X - #A).choose (#B) : ℝ) / (Fintype.card X).choose (#B) := by
  rw [equation36 hXY A B 0, mul_div_assoc, div_self (by positivity), mul_one]
  exact hypergeomProb_zero_eq h

/-- `P̂(m)`: the probability that a vertex with `k` of the `e` half-edges of a block has exactly
`m` self-loops in a uniformly random pairing:
`C(k, 2m) (2m - 1)!! ((e - k)! / (e - 2k + 2m)!) (e - 2k + 2m - 1)!! / (e - 1)!!`. -/
noncomputable def loopProb (e k m : ℕ) : ℝ :=
  if 2 * m ≤ k then
    ((k.choose (2 * m)) * (2 * m - 1).doubleFactorial * ((e - k).factorial : ℝ) /
        (e - 2 * k + 2 * m).factorial * (e - 2 * k + 2 * m - 1).doubleFactorial) /
      (e - 1).doubleFactorial
  else 0

/-- `P̂(m)` is the law of the number of self-loops of the vertex. -/
theorem loopProb_spec {T : Type*} [Fintype T] [DecidableEq T] (hT : Even (Fintype.card T))
    (K : Finset T) (hK : 2 * #K ≤ Fintype.card T) (m : ℕ) :
    (Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ #{x ∈ K | σ x ∈ K} = 2 * m} : ℝ) /
        Nat.card {σ : Equiv.Perm T // IsPairing σ} =
      loopProb (Fintype.card T) (#K) m := by
  rw [equation38_diag hT, law_natCard]
  unfold loopProb
  split_ifs with hm
  · rw [law_card_loops univ K (subset_univ K) (by rwa [card_univ]) (by rwa [card_univ]) m hm,
      card_univ]
    set e := Fintype.card T
    have h1 : (e - 2 * #K + 2 * m).factorial * (e - #K).descFactorial (#K - 2 * m) =
        (e - #K).factorial := by
      rw [← Nat.factorial_mul_descFactorial (show #K - 2 * m ≤ e - #K by omega),
        show e - #K - (#K - 2 * m) = e - 2 * #K + 2 * m by omega]
    have h2 : ((e - 2 * #K + 2 * m).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((e - 1).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
    rw [← h1]
    simp only [Nat.cast_mul]
    field_simp
  · rw [filter_eq_empty_iff.2 fun σ _ (h : #{x ∈ K | σ x ∈ K} = 2 * m) =>
      hm (h ▸ card_filter_le _ _)]
    simp

end Peixoto2012
