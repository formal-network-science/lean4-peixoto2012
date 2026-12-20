module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Logic.Relation

/-! # Taylor (1981): realizations of a degree sequence are connected by switchings

R. Taylor, *Constrained switchings in graphs*, in Combinatorial Mathematics VIII
(K. L. McAvaney, ed.), Lecture Notes in Mathematics 884, Springer, 1981, pp. 314-336.

A switching replaces two edges `uv` and `xy` of a simple graph, on four distinct vertices, by
`uy` and `xv`, when these are not edges; it keeps every degree. Any two simple graphs on the same
vertices with the same degrees are joined by a sequence of switchings. -/

@[expose] public section

namespace External.Taylor1981

open Finset

variable {V : Type*}

/-- `G'` is obtained from `G` by switching the edges `uv`, `xy` into `uy`, `xv`. -/
def IsSwitching (G G' : SimpleGraph V) (u v x y : V) : Prop :=
  G.Adj u v ∧ G.Adj x y ∧ u ≠ y ∧ x ≠ v ∧ ¬ G.Adj u y ∧ ¬ G.Adj x v ∧ s(u, v) ≠ s(x, y) ∧
    G'.edgeSet = (G.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, y), s(x, v)}

/-- One switching step. -/
def SwitchStep (G G' : SimpleGraph V) : Prop := ∃ u v x y, IsSwitching G G' u v x y

section Switching

variable {G G' : SimpleGraph V} {u v x y : V}

/-- The adjacency of the switched graph: the edges of `G` other than `uv`, `xy`, and the edges
`uy`, `xv`. -/
theorem samp_isSwitching_adj (h : IsSwitching G G' u v x y) (i j : V) :
    G'.Adj i j ↔ (G.Adj i j ∧ ¬ s(i, j) = s(u, v) ∧ ¬ s(i, j) = s(x, y)) ∨
      s(i, j) = s(u, y) ∨ s(i, j) = s(x, v) := by
  rw [← SimpleGraph.mem_edgeSet, h.2.2.2.2.2.2.2]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.mem_edgeSet, not_or]

/-- The four end points of a switching are distinct. -/
theorem samp_isSwitching_ne (h : IsSwitching G G' u v x y) :
    u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
  obtain ⟨huv, hxy, huy, hxv, huy', hxv', -, -⟩ := h
  refine ⟨huv.ne, ?_, huy, fun h => hxv h.symm, ?_, hxy.ne⟩
  · rintro rfl
    exact hxv' huv
  · rintro rfl
    exact huy' huv

/-- A switching is undone by a switching. -/
theorem samp_isSwitching_symm (h : IsSwitching G G' u v x y) : IsSwitching G' G u y x v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := samp_isSwitching_ne h
  have hadj := samp_isSwitching_adj h
  obtain ⟨huv, hxy, huy, hxv, huy', hxv', hne, hE⟩ := h
  refine ⟨(hadj u y).2 (Or.inr (Or.inl rfl)), (hadj x v).2 (Or.inr (Or.inr rfl)), h1, h6, ?_,
    ?_, ?_, ?_⟩
  · rw [hadj]
    simp [h1, h2, h3, h5]
  · rw [hadj]
    simp [h2.symm, h4.symm, h5.symm, h6, h6.symm]
  · simp [h2, h1]
  · have a1 : s(u, v) ∈ G.edgeSet := huv
    have a2 : s(x, y) ∈ G.edgeSet := hxy
    have a3 : s(u, y) ∉ G.edgeSet := huy'
    have a4 : s(x, v) ∉ G.edgeSet := hxv'
    ext e
    rw [hE]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have b1 : e = s(u, v) → e ∈ G.edgeSet := fun he => he ▸ a1
    have b2 : e = s(x, y) → e ∈ G.edgeSet := fun he => he ▸ a2
    have b3 : e = s(u, y) → e ∉ G.edgeSet := fun he => he ▸ a3
    have b4 : e = s(x, v) → e ∉ G.edgeSet := fun he => he ▸ a4
    tauto

/-- A proposal whose new edges are absent is realized by a switching. -/
theorem samp_exists_isSwitching (huv : G.Adj u v) (hxy : G.Adj x y) (huy : u ≠ y) (hxv : x ≠ v)
    (huy' : ¬ G.Adj u y) (hxv' : ¬ G.Adj x v) (hne : s(u, v) ≠ s(x, y)) :
    ∃ G', IsSwitching G G' u v x y := by
  refine ⟨SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, y), s(x, v)}),
    huv, hxy, huy, hxv, huy', hxv', hne, ?_⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Sym2.mem_diagSet, and_iff_left_iff_imp]
  rintro (⟨he, -⟩ | he)
  · exact G.not_isDiag_of_mem_edgeSet he
  · rcases he with rfl | rfl <;> simpa [Sym2.mk_isDiag_iff]

/-- The switched graph is determined by the switching. -/
theorem samp_isSwitching_unique {G₁ G₂ : SimpleGraph V} (h₁ : IsSwitching G G₁ u v x y)
    (h₂ : IsSwitching G G₂ u v x y) : G₁ = G₂ :=
  SimpleGraph.edgeSet_inj.1 (h₁.2.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2.2.symm)

/-- A graph is not its own switching: the new edge `uy` is not an edge of `G`. -/
theorem samp_isSwitching_ne_self (h : IsSwitching G G' u v x y) : G ≠ G' := by
  rintro rfl
  exact h.2.2.2.2.1 ((samp_isSwitching_adj h u y).2 (Or.inr (Or.inl rfl)))

/-- Neighborhoods related by a permutation have the same size. -/
private theorem card_neighborSet_eq_of_perm {G G' : SimpleGraph V} (i : V) (σ : Equiv.Perm V)
    (h : ∀ j, G'.Adj i j ↔ G.Adj i (σ j)) :
    Nat.card (G'.neighborSet i) = Nat.card (G.neighborSet i) :=
  Nat.card_congr (Equiv.subtypeEquiv σ h)

/-- Replacing one neighbor `a` of `i` by a non-neighbor `b` keeps the degree of `i`. -/
private theorem card_neighborSet_eq_of_exchange [DecidableEq V] {G G' : SimpleGraph V}
    (i a b : V) (ha : G.Adj i a) (hb : ¬ G.Adj i b)
    (h : ∀ j, G'.Adj i j ↔ (G.Adj i j ∧ j ≠ a) ∨ j = b) :
    Nat.card (G'.neighborSet i) = Nat.card (G.neighborSet i) := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  refine card_neighborSet_eq_of_perm i (Equiv.swap a b) fun j => ?_
  rw [h]
  by_cases hja : j = a
  · subst hja
    simp [hab, hb]
  by_cases hjb : j = b
  · subst hjb
    simp [ha]
  rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
  simp [hja, hjb]

/-- A switching keeps every degree. -/
theorem samp_isSwitching_card_neighborSet (h : IsSwitching G G' u v x y) (i : V) :
    Nat.card (G'.neighborSet i) = Nat.card (G.neighborSet i) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := samp_isSwitching_ne h
  have hadj := samp_isSwitching_adj h
  obtain ⟨huv, hxy, huy, hxv, huy', hxv', hne, -⟩ := h
  by_cases hu : i = u
  · subst hu
    refine card_neighborSet_eq_of_exchange i v y huv huy' fun j => ?_
    rw [hadj]
    simp [h1, h2, h3]
  by_cases hv : i = v
  · subst hv
    refine card_neighborSet_eq_of_exchange i u x huv.symm (fun e => hxv' e.symm) fun j => ?_
    rw [hadj]
    simp [h4, h5, h1.symm]
  by_cases hx : i = x
  · subst hx
    refine card_neighborSet_eq_of_exchange i y v hxy hxv' fun j => ?_
    rw [hadj]
    simp [h6, h2.symm, h4.symm]
  by_cases hy : i = y
  · subst hy
    refine card_neighborSet_eq_of_exchange i x u hxy.symm (fun e => huy' e.symm) fun j => ?_
    rw [hadj]
    simp [h3.symm, h5.symm, h6.symm]
  refine card_neighborSet_eq_of_perm i (Equiv.refl V) fun j => ?_
  rw [hadj]
  simp [hu, hv, hx, hy]

/-- A switching step is undone by a switching step. -/
theorem samp_switchStep_symm {G G' : SimpleGraph V} (h : SwitchStep G G') : SwitchStep G' G := by
  obtain ⟨u, v, x, y, h⟩ := h
  exact ⟨u, y, x, v, samp_isSwitching_symm h⟩

end Switching

section Connected

variable [Fintype V]

open Classical in
/-- The red neighbors of `b`: its neighbors in `G` that are not neighbors in `H`. -/
private noncomputable def redNbr (G H : SimpleGraph V) (b : V) : Finset V :=
  {w | G.Adj b w ∧ ¬ H.Adj b w}

private theorem mem_redNbr {G H : SimpleGraph V} {b w : V} :
    w ∈ redNbr G H b ↔ G.Adj b w ∧ ¬ H.Adj b w := by
  simp [redNbr]

open Classical in
/-- The edges of `G` that are not edges of `H`. -/
private noncomputable def redEdges (G H : SimpleGraph V) : Finset (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ e ∉ H.edgeSet}

private theorem mk_mem_redEdges {G H : SimpleGraph V} {a b : V} :
    s(a, b) ∈ redEdges G H ↔ G.Adj a b ∧ ¬ H.Adj a b := by
  simp [redEdges]

open Classical in
/-- The degree as the size of a finite set. -/
private theorem natCard_neighborSet (G : SimpleGraph V) (i : V) :
    Nat.card (G.neighborSet i) = #({w | G.Adj i w} : Finset V) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

open Classical in
/-- The degree splits into the common neighbors and the red neighbors. -/
private theorem card_adj_split (G H : SimpleGraph V) (i : V) :
    #({w | G.Adj i w} : Finset V) =
      #({w | G.Adj i w ∧ H.Adj i w} : Finset V) + #(redNbr G H i) := by
  rw [← card_filter_add_card_filter_not (s := ({w | G.Adj i w} : Finset V)) (H.Adj i)]
  simp only [filter_filter, redNbr]

/-- With equal degrees, every vertex has as many red neighbors as blue neighbors. -/
private theorem card_redNbr_eq (G H : SimpleGraph V)
    (hdeg : ∀ i, Nat.card (G.neighborSet i) = Nat.card (H.neighborSet i)) (i : V) :
    #(redNbr G H i) = #(redNbr H G i) := by
  classical
  have h1 := card_adj_split G H i
  have h2 := card_adj_split H G i
  have h3 := hdeg i
  rw [natCard_neighborSet, natCard_neighborSet] at h3
  have h4 : #({w | G.Adj i w ∧ H.Adj i w} : Finset V) =
      #({w | H.Adj i w ∧ G.Adj i w} : Finset V) := by
    congr 1
    ext w
    simp [and_comm]
  rw [h4] at h1
  omega

/-- The exchange configuration: a red edge `ab`, a blue edge `bc` and a red edge `cd` with
`a ≠ d` and `ad` not red. It is found at a vertex `b` of largest red degree: if every red
neighbor `a ≠ d` of `b` were a red neighbor of `d`, then `d` would have more red neighbors
than `b`. -/
private theorem exists_config (G H : SimpleGraph V)
    (hdeg : ∀ i, #(redNbr G H i) = #(redNbr H G i))
    (a₀ b₀ : V) (h₀ : G.Adj a₀ b₀ ∧ ¬ H.Adj a₀ b₀) :
    ∃ a b c d, (G.Adj a b ∧ ¬ H.Adj a b) ∧ (H.Adj b c ∧ ¬ G.Adj b c) ∧
      (G.Adj c d ∧ ¬ H.Adj c d) ∧ a ≠ d ∧ ¬ (G.Adj a d ∧ ¬ H.Adj a d) := by
  classical
  have : Nonempty V := ⟨a₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun i => #(redNbr G H i)
  have hpos : 0 < #(redNbr G H b) :=
    lt_of_lt_of_le (card_pos.2 ⟨b₀, mem_redNbr.2 h₀⟩) (hb a₀)
  rw [hdeg] at hpos
  obtain ⟨c, hc⟩ := card_pos.1 hpos
  rw [mem_redNbr] at hc
  have hpos' : 0 < #(redNbr G H c) := by
    rw [hdeg]
    exact card_pos.2 ⟨b, mem_redNbr.2 ⟨hc.1.symm, fun e => hc.2 e.symm⟩⟩
  obtain ⟨d, hd⟩ := card_pos.1 hpos'
  rw [mem_redNbr] at hd
  by_contra hcon
  have key : ∀ a ∈ redNbr G H b, a ≠ d → a ∈ redNbr G H d := by
    intro a ha had
    rw [mem_redNbr] at ha ⊢
    by_contra hn
    refine hcon ⟨a, b, c, d, ⟨ha.1.symm, fun e => ha.2 e.symm⟩, hc, hd, had, fun h => hn ?_⟩
    exact ⟨h.1.symm, fun e => h.2 e.symm⟩
  have hcb : c ∉ redNbr G H b := fun h => hc.2 (mem_redNbr.1 h).1
  have hbb : b ∉ redNbr G H b := fun h => G.irrefl (mem_redNbr.1 h).1
  have hbc : b ≠ c := hc.1.ne
  have hcd : c ∈ redNbr G H d := mem_redNbr.2 ⟨hd.1.symm, fun e => hd.2 e.symm⟩
  have hmax := hb d
  by_cases hdb : d ∈ redNbr G H b
  · have hbd : b ∈ redNbr G H d := by
      rw [mem_redNbr] at hdb ⊢
      exact ⟨hdb.1.symm, fun e => hdb.2 e.symm⟩
    have hsub : insert b (insert c ((redNbr G H b).erase d)) ⊆ redNbr G H d := by
      intro w hw
      simp only [mem_insert, mem_erase] at hw
      rcases hw with rfl | rfl | ⟨hwd, hw⟩
      · exact hbd
      · exact hcd
      · exact key w hw hwd
    have hle := card_le_card hsub
    rw [card_insert_of_notMem, card_insert_of_notMem (fun h => hcb (mem_of_mem_erase h)),
      card_erase_of_mem hdb] at hle
    · have : 0 < #(redNbr G H b) := card_pos.2 ⟨d, hdb⟩
      omega
    · simp only [mem_insert, mem_erase, not_or]
      exact ⟨hbc, fun h => hbb h.2⟩
  · have hsub : insert c (redNbr G H b) ⊆ redNbr G H d := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact hcd
      · exact key w hw fun e => hdb (e ▸ hw)
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hcb] at hle
    omega

/-- The number of red edges decreases when the red edges of the new pair of graphs are red edges
of the old pair other than `ab` and `cd`, or the edge `ad`. -/
private theorem card_redEdges_lt {G H G' H' : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b ∧ ¬ H.Adj a b) (hcd : G.Adj c d ∧ ¬ H.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hsub : ∀ i j, G'.Adj i j ∧ ¬ H'.Adj i j →
      (G.Adj i j ∧ ¬ H.Adj i j ∧ s(i, j) ≠ s(a, b) ∧ s(i, j) ≠ s(c, d)) ∨ s(i, j) = s(a, d)) :
    #(redEdges G' H') < #(redEdges G H) := by
  classical
  have h1 : s(a, b) ∈ redEdges G H := mk_mem_redEdges.2 hab
  have h2 : s(c, d) ∈ (redEdges G H).erase s(a, b) :=
    mem_erase.2 ⟨hne.symm, mk_mem_redEdges.2 hcd⟩
  have hs : redEdges G' H' ⊆ insert s(a, d) (((redEdges G H).erase s(a, b)).erase s(c, d)) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rcases hsub i j (mk_mem_redEdges.1 he) with ⟨hG, hH, hne1, hne2⟩ | he'
      · exact mem_insert_of_mem
          (mem_erase.2 ⟨hne2, mem_erase.2 ⟨hne1, mk_mem_redEdges.2 ⟨hG, hH⟩⟩⟩)
      · rw [he']
        exact mem_insert_self _ _
  have hle := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_erase_of_mem h2, card_erase_of_mem h1] at hle
  have : 1 < #(redEdges G H) := by
    have := card_le_card (show {s(a, b), s(c, d)} ⊆ redEdges G H by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact h1
      · exact (mem_erase.1 h2).2)
    rw [card_pair hne] at this
    omega
  omega

end Connected

/-- Two simple graphs on a finite vertex set with the same degrees are joined by a sequence of
switchings (`cite:taylor1981`).

Proof: an exchange argument of this formalization (the statement is the classical one, Bereg and
Ito 2017, Theorem 4), by induction on the number of edges of `G` that are not edges of `H` (the red edges; the edges of `H` not in `G`
are the blue ones, and every vertex has as many red as blue edges). At a vertex `b` of largest red
degree there are a red edge `ab`, a blue edge `bc` and a red edge `cd` with `a ≠ d` and `ad` not
red. If `ad` is not an edge of `G`, switching `ab`, `cd` into `bc`, `ad` in `G` removes the red
edges `ab`, `cd` and adds at most the red edge `ad`; otherwise `ad` is an edge of both graphs and
switching `bc`, `ad` into `ab`, `cd` in `H` does the same. -/
theorem switching_connected [Finite V] (G H : SimpleGraph V)
    (hdeg : ∀ i, Nat.card (G.neighborSet i) = Nat.card (H.neighborSet i)) :
    Relation.ReflTransGen SwitchStep G H := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨n, hn⟩ : ∃ n, #(redEdges G H) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
  by_cases hR : ∃ a b, G.Adj a b ∧ ¬ H.Adj a b
  · obtain ⟨a₀, b₀, h₀⟩ := hR
    obtain ⟨a, b, c, d, hab, hbc, hcd, had, had'⟩ :=
      exists_config G H (card_redNbr_eq G H hdeg) a₀ b₀ h₀
    have hac : a ≠ c := fun e => hbc.2 (e ▸ hab.1.symm)
    have hbd : b ≠ d := fun e => hbc.2 (e ▸ hcd.1.symm)
    have hne : s(a, b) ≠ s(c, d) := by
      simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
      exact ⟨fun _ => hbd, fun _ => hbc.1.ne⟩
    by_cases hadG : G.Adj a d
    · -- switch `bc`, `ad` into `ab`, `cd` in `H`
      have hadH : H.Adj a d := by
        by_contra h
        exact had' ⟨hadG, h⟩
      obtain ⟨H', hsw⟩ := samp_exists_isSwitching (G := H) hbc.1 hadH.symm hab.1.ne'
        hcd.1.ne' (fun e => hab.2 e.symm) (fun e => hcd.2 e.symm)
        (by simp [hab.1.ne', hbd])
      have hdeg' : ∀ i, Nat.card (G.neighborSet i) = Nat.card (H'.neighborSet i) := fun i => by
        rw [samp_isSwitching_card_neighborSet hsw, hdeg]
      have hlt : #(redEdges G H') < n := by
        rw [← hn]
        refine card_redEdges_lt hab hcd hne fun i j hij => ?_
        rw [samp_isSwitching_adj hsw] at hij
        obtain ⟨hG, hH'⟩ := hij
        simp only [not_or, not_and, not_not] at hH'
        obtain ⟨hH1, hH2, hH3⟩ := hH'
        by_cases hH : H.Adj i j
        · by_cases h : s(i, j) = s(b, c)
          · rw [← SimpleGraph.mem_edgeSet, h] at hG
            exact absurd hG hbc.2
          · exact Or.inr ((hH1 hH h).trans Sym2.eq_swap)
        · exact Or.inl ⟨hG, hH, fun e => hH2 (e.trans Sym2.eq_swap),
            fun e => hH3 (e.trans Sym2.eq_swap)⟩
      exact (ih _ hlt G H' hdeg' rfl).tail ⟨b, a, d, c, samp_isSwitching_symm hsw⟩
    · -- switch `ab`, `cd` into `bc`, `ad` in `G`
      obtain ⟨G', hsw⟩ := samp_exists_isSwitching (G := G) hab.1.symm hcd.1.symm hbc.1.ne
        had.symm hbc.2 (fun e => hadG e.symm)
        (by rw [Sym2.eq_swap, show s(d, c) = s(c, d) from Sym2.eq_swap]; exact hne)
      have hdeg' : ∀ i, Nat.card (G'.neighborSet i) = Nat.card (H.neighborSet i) := fun i => by
        rw [samp_isSwitching_card_neighborSet hsw, hdeg]
      have hlt : #(redEdges G' H) < n := by
        rw [← hn]
        refine card_redEdges_lt hab hcd hne fun i j hij => ?_
        obtain ⟨hG', hH⟩ := hij
        rw [samp_isSwitching_adj hsw] at hG'
        rcases hG' with ⟨hG, h1, h2⟩ | h | h
        · exact Or.inl ⟨hG, hH, fun e => h1 (e.trans Sym2.eq_swap),
            fun e => h2 (e.trans Sym2.eq_swap)⟩
        · rw [← SimpleGraph.mem_edgeSet, h] at hH
          exact absurd hbc.1 hH
        · exact Or.inr (h.trans Sym2.eq_swap)
      exact Relation.ReflTransGen.head ⟨b, a, d, c, hsw⟩ (ih _ hlt G' H hdeg' rfl)
  · simp only [not_exists, not_and, not_not] at hR
    have hHG : ∀ a b, H.Adj a b → G.Adj a b := by
      intro a b hab
      by_contra hn'
      have h0 : #(redNbr G H a) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_redNbr] at hw
        exact hw.2 (hR a w hw.1)
      rw [card_redNbr_eq G H hdeg, card_eq_zero, eq_empty_iff_forall_notMem] at h0
      exact h0 b (mem_redNbr.2 ⟨hab, hn'⟩)
    have : G = H := by
      ext a b
      exact ⟨hR a b, hHG a b⟩
    subst this
    exact Relation.ReflTransGen.refl

end External.Taylor1981
