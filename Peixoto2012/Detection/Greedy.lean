module

public import Peixoto2012.Detection.LogLikelihood

/-! # Sec. VI: the cost of a greedy update

The maximization of Eq. (60) moves one vertex at a time to the block where `L` is largest, and
the paper states that "the algorithmic complexity of updating the membership of a single vertex in
such a greedy manner is `O(B(B(L + 1) + ⟨k⟩))`".

The cost model: the algorithm keeps the statistics of the partition (`e_rs`, `e_r`, `n_r` and the
sums `∑_{i ∈ r} k_i^j`, `j ≤ L + 1`) in arrays, which it reads and writes in one step each, reads
the adjacency list of the vertex (its neighbours, with multiplicity, the vertex itself `A_ii`
times), and runs in a state monad that counts steps; each step evaluates a closed-form expression
with a bounded number of arithmetic operations and array accesses (powers are built up by
multiplication, one step each). The change of `L` under a move touches only the pairs of blocks
that meet the old or the new block of the vertex, `O(B)` of them, each a sum of `L + 1` terms, for
each of the `B` candidate blocks; writing the new statistics of the two blocks after the move
takes `O(B + L)` more steps.

* `deltaL_correct`: the change it computes is the change of Eq. (60);
* `greedyMove_spec`: the move it chooses maximizes Eq. (60);
* `greedyMove_cost`: it takes `O(B (B (L + 1) + k_i))` steps. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

/-- A computation that counts its steps. -/
abbrev Costed (α : Type) := StateM ℕ α

/-- One step: a value computed by a bounded number of arithmetic operations. -/
def step {α : Type} (a : α) : Costed α := modify (· + 1) *> pure a

variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}

/-- The statistics of a partition into `B` blocks: `e_rs`, `e_r`, `n_r`, and `∑_{i ∈ r} k_i^j`. -/
structure BlockStats (B : ℕ) where
  /-- `e_rs`. -/
  e : Fin B → Fin B → ℝ
  /-- `e_r`. -/
  deg : Fin B → ℝ
  /-- `n_r`. -/
  size : Fin B → ℝ
  /-- `∑_{i ∈ r} k_i^j`. -/
  mom : Fin B → ℕ → ℝ

/-- The statistics of the partition `b` of the multigraph `A`. -/
noncomputable def statsOf (A : V → V → ℕ) (b : V → Fin B) : BlockStats B where
  e r s := blockEdges b A r s
  deg r := partitionBlockDegree A b r
  size r := blockSize b r
  mom r j := ∑ i with b i = r, (matrixDegree A i : ℝ) ^ j

/-- The term of the pair of blocks `(t, u)` in Eq. (60), from the statistics, in `L + 2` steps:
the powers `(e_tu / (e_t e_u))^{l+2}` are built up by multiplication. -/
noncomputable def pairTerm (L : ℕ) (etu et eu nt nu : ℝ) (Mt Mu : ℕ → ℝ) : Costed ℝ := do
  let y ← step (etu / (et * eu), etu * log (etu / (et * eu)))
  let r ← (List.range L).foldlM (fun (acc : ℝ × ℝ) l => step
    (acc.1 * y.1, acc.2 + nt * nu * (acc.1 * y.1) *
      (Mt (l + 2) / nt) * (Mu (l + 2) / nu) / ((l + 1) * (l + 2)))) (y.1, y.2)
  pure r.2

/-- The block counts after moving a vertex with neighbour counts `c` (towards each block, the
vertex itself excluded) and diagonal entry `a = A_ii` from block `r` to block `s ≠ r`. -/
def movedEdges (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ) (t u : Fin B) : ℝ :=
  if t = r ∧ u = r then st.e r r - 2 * c r - a
  else if t = s ∧ u = s then st.e s s + 2 * c s + a
  else if (t = r ∧ u = s) ∨ (t = s ∧ u = r) then st.e r s - c s + c r
  else if t = r then st.e r u - c u
  else if u = r then st.e t r - c t
  else if t = s then st.e s u + c u
  else if u = s then st.e t s + c t
  else st.e t u

/-- The block statistics after moving a vertex from `r` to `s`; `kp j` is the power `k^j` of its
degree `k = kp 1`, read from a table. -/
def movedStats (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ) (kp : ℕ → ℝ) :
    BlockStats B where
  e := movedEdges st r s c a
  deg t := st.deg t - (if t = r then kp 1 else 0) + (if t = s then kp 1 else 0)
  size t := st.size t - (if t = r then 1 else 0) + (if t = s then 1 else 0)
  mom t j := st.mom t j - (if t = r then kp j else 0) + (if t = s then kp j else 0)

/-- The table of the powers `k^j`, `j ≤ L + 1`, built by multiplication in `L + 2` steps. -/
noncomputable def powTable (L : ℕ) (k : ℝ) : Costed (ℕ → ℝ) :=
  (List.range (L + 2)).foldlM (fun tab j =>
    step (Function.update tab j (if j = 0 then 1 else tab (j - 1) * k))) (fun _ => 0)

/-- The pairs of blocks that meet `r` or `s`, each once. -/
def affectedPairs (r s : Fin B) : List (Fin B × Fin B) :=
  (List.finRange B).flatMap fun t =>
    [(r, t), (s, t)] ++ if t ≠ r ∧ t ≠ s then [(t, r), (t, s)] else []

/-- The change of Eq. (60) when a vertex with neighbour counts `c`, diagonal entry `a` and table
of degree powers `kp` moves from `r` to `s`, from the statistics. -/
noncomputable def deltaL (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ)
    (kp : ℕ → ℝ) : Costed ℝ :=
  if r = s then pure 0 else
    (affectedPairs r s).foldlM (fun acc x => do
      let st' := movedStats st r s c a kp
      let new ← pairTerm L (st'.e x.1 x.2) (st'.deg x.1) (st'.deg x.2) (st'.size x.1)
        (st'.size x.2) (st'.mom x.1) (st'.mom x.2)
      let old ← pairTerm L (st.e x.1 x.2) (st.deg x.1) (st.deg x.2) (st.size x.1)
        (st.size x.2) (st.mom x.1) (st.mom x.2)
      step (acc + (new - old))) 0

/-- The neighbour counts `c_t` of vertex `i` towards each block, and `a = A_ii`, read from its
adjacency list in one step per entry. -/
noncomputable def neighborCounts (b : V → Fin B) (i : V) (adj : List V) :
    Costed ((Fin B → ℝ) × ℝ) :=
  adj.foldlM (fun acc j => step (if j = i then (acc.1, acc.2 + 1)
    else (Function.update acc.1 (b j) (acc.1 (b j) + 1), acc.2))) (fun _ => 0, 0)

/-- The writes of the new statistics of blocks `r` and `s` after a move: rows and columns `r`, `s`
of `e`, and `e_t`, `n_t`, `∑_{i ∈ t} k_i^j` (`j ≤ L + 1`) for `t ∈ {r, s}`, one step per entry
written; the statistics are returned as the functions `movedStats`, which these writes tabulate. -/
noncomputable def writeStats (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ)
    (kp : ℕ → ℝ) : Costed (BlockStats B) := do
  (List.range (4 * B + 2 * (L + 4))).forM fun _ => modify (· + 1)
  pure (if r = s then st else movedStats st r s c a kp)

/-- The greedy update of vertex `i`: the block that maximizes Eq. (60), staying in its block
unless another one is strictly better, and the statistics of the partition after the move. -/
noncomputable def greedyMove (L : ℕ) (st : BlockStats B) (b : V → Fin B) (i : V) (adj : List V) :
    Costed (Fin B × BlockStats B) := do
  let ca ← neighborCounts b i adj
  let kp ← powTable L adj.length
  let best ← (List.finRange B).foldlM (fun best s => do
    let d ← deltaL L st (b i) s ca.1 ca.2 kp
    step (if best.2 < d then (s, d) else best)) (b i, (0 : ℝ))
  let st' ← writeStats L st (b i) best.1 ca.1 ca.2 kp
  pure (best.1, st')

/-! ### Programs with a fixed value and a fixed number of steps -/

/-- `m` returns `v` after `c` steps, whatever the count it starts from. -/
private def Runs {α : Type} (m : Costed α) (v : α) (c : ℕ) : Prop :=
  ∀ n, m.run n = (v, n + c)

private lemma Runs.congr {α : Type} {m : Costed α} {v v' : α} {c c' : ℕ} (h : Runs m v c)
    (hv : v = v') (hc : c = c') : Runs m v' c' := hv ▸ hc ▸ h

private lemma runs_pure {α : Type} (a : α) : Runs (pure a : Costed α) a 0 := fun _ => rfl

private lemma runs_step {α : Type} (a : α) : Runs (step a) a 1 := fun _ => rfl

private lemma runs_modify : Runs (modify (· + 1) : Costed PUnit) () 1 := fun _ => rfl

private lemma runs_bind {α β : Type} {m : Costed α} {f : α → Costed β} {v : α} {w : β}
    {c d e : ℕ} (hm : Runs m v c) (hf : Runs (f v) w d) (he : c + d = e) :
    Runs (m >>= f) w e := by
  intro n
  rw [StateT.run_bind, hm n]
  show (f v).run (n + c) = _
  rw [hf, ← he, Nat.add_assoc]

private lemma Runs.run' {α : Type} {m : Costed α} {v : α} {c : ℕ} (hm : Runs m v c) (n : ℕ) :
    m.run' n = v := by
  show (·.1) <$> m.run n = v
  rw [hm n]
  rfl

private lemma Runs.run_snd {α : Type} {m : Costed α} {v : α} {c : ℕ} (hm : Runs m v c) :
    (m.run 0).2 = c := by
  rw [hm 0, Nat.zero_add]

/-- A fold whose body takes a number of steps that depends on the element only. -/
private lemma runs_foldlM {α β : Type} (f : α → β → Costed α) (g : α → β → α) (h : β → ℕ)
    (l : List β) (hf : ∀ a x, x ∈ l → Runs (f a x) (g a x) (h x)) (a : α) :
    Runs (l.foldlM f a) (l.foldl g a) (l.map h).sum := by
  induction l generalizing a with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    exact runs_bind (hf a x (by simp)) (ih (fun a y hy => hf a y (by simp [hy])) _) rfl

private lemma runs_forM {β : Type} (l : List β) :
    Runs (l.forM fun _ => (modify (· + 1) : Costed PUnit)) () l.length := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    rw [List.length_cons, Nat.add_comm]
    exact runs_bind (f := fun _ => l.forM fun _ => (modify (· + 1) : Costed PUnit))
      runs_modify ih rfl

private lemma foldl_add_eq_sum {β : Type} (G : β → ℝ) (l : List β) (a : ℝ) :
    l.foldl (fun acc x => acc + G x) a = a + (l.map G).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private lemma sum_map_const {β : Type} (l : List β) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

/-! ### The term of a pair of blocks -/

/-- The value of `pairTerm`. -/
private noncomputable def pairVal (L : ℕ) (etu et eu nt nu : ℝ) (Mt Mu : ℕ → ℝ) : ℝ :=
  etu * log (etu / (et * eu)) + ∑ l ∈ range L, nt * nu * (etu / (et * eu)) ^ (l + 2) *
    (Mt (l + 2) / nt) * (Mu (l + 2) / nu) / ((l + 1) * (l + 2))

private lemma pair_foldl (y z nt nu : ℝ) (Mt Mu : ℕ → ℝ) (L : ℕ) :
    (List.range L).foldl (fun (acc : ℝ × ℝ) (l : ℕ) => (acc.1 * y, acc.2 + nt * nu * (acc.1 * y) *
      (Mt (l + 2) / nt) * (Mu (l + 2) / nu) / ((l + 1) * (l + 2)))) (y, z) =
    (y ^ (L + 1), z + ∑ l ∈ range L, nt * nu * y ^ (l + 2) *
      (Mt (l + 2) / nt) * (Mu (l + 2) / nu) / ((l + 1) * (l + 2))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Prod.mk.injEq]
    constructor <;> ring

/-- `pairTerm` returns the term of Eq. (60) of a pair of blocks in `L + 1` steps. -/
private lemma runs_pairTerm (L : ℕ) (etu et eu nt nu : ℝ) (Mt Mu : ℕ → ℝ) :
    Runs (pairTerm L etu et eu nt nu Mt Mu) (pairVal L etu et eu nt nu Mt Mu) (L + 1) := by
  have hf := runs_foldlM (fun (acc : ℝ × ℝ) (l : ℕ) => step (acc.1 * (etu / (et * eu)),
      acc.2 + nt * nu * (acc.1 * (etu / (et * eu))) * (Mt (l + 2) / nt) * (Mu (l + 2) / nu) /
        ((l + 1) * (l + 2))))
    _ (fun _ => 1) (List.range L) (fun a x _ => runs_step _)
    (etu / (et * eu), etu * log (etu / (et * eu)))
  rw [pair_foldl, sum_map_const, List.length_range, mul_one] at hf
  unfold pairTerm
  exact runs_bind (runs_step _) (runs_bind hf (runs_pure _) rfl) (by omega)

/-! ### The neighbour counts and the table of powers -/

private lemma nc_foldl (b : V → Fin B) (i : V) (adj : List V) (c0 : Fin B → ℝ) (a0 : ℝ) :
    adj.foldl (fun acc j => if j = i then (acc.1, acc.2 + 1)
      else (Function.update acc.1 (b j) (acc.1 (b j) + 1), acc.2)) (c0, a0) =
    (fun t => c0 t + ∑ j ∈ {i}ᶜ, if b j = t then (adj.count j : ℝ) else 0,
      a0 + adj.count i) := by
  induction adj generalizing c0 a0 with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons]
    by_cases hx : x = i
    · subst hx
      rw [ite_eq_left rfl, ih]
      refine Prod.ext (funext fun t => ?_) ?_
      · simp only
        congr 1
        refine sum_congr rfl fun j hj => ?_
        have hj : x ≠ j := fun h => by simp [h] at hj
        simp [hj]
      · simp only [List.count_cons, beq_self_eq_true, ite_true]
        push_cast; ring
    · rw [ite_eq_right hx, ih]
      refine Prod.ext (funext fun t => ?_) ?_
      · simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
        have h1 : ∑ j ∈ ({i}ᶜ : Finset V),
            (if b j = t then (l.count j : ℝ) + (if x = j then 1 else 0) else 0) =
            ∑ j ∈ ({i}ᶜ : Finset V), (if b j = t then (l.count j : ℝ) else 0) +
              ∑ j ∈ ({i}ᶜ : Finset V), (if x = j then (if b j = t then (1 : ℝ) else 0) else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          by_cases h1 : b j = t <;> by_cases h2 : x = j <;> simp [h1, h2]
        rw [h1, sum_ite_eq]
        have hxi : x ∈ ({i}ᶜ : Finset V) := by simpa using hx
        rw [ite_eq_left hxi]
        by_cases ht : t = b x
        · subst ht; rw [Function.update_self, ite_eq_left rfl]; ring
        · rw [Function.update_of_ne ht, ite_eq_right (Ne.symm ht)]; ring
      · simp [hx]

private noncomputable def ncVal (b : V → Fin B) (i : V) (adj : List V) : (Fin B → ℝ) × ℝ :=
  adj.foldl (fun acc j => if j = i then (acc.1, acc.2 + 1)
      else (Function.update acc.1 (b j) (acc.1 (b j) + 1), acc.2)) (fun _ => 0, 0)

omit [Fintype V] in
private lemma runs_neighborCounts (b : V → Fin B) (i : V) (adj : List V) :
    Runs (neighborCounts b i adj) (ncVal b i adj) adj.length := by
  unfold neighborCounts ncVal
  exact (runs_foldlM _ _ (fun _ => 1) adj (fun a x _ => runs_step _) _).congr rfl
    (by rw [sum_map_const, mul_one])

private lemma ncVal_eq (b : V → Fin B) (i : V) (adj : List V) :
    ncVal b i adj = (fun t => ∑ j ∈ {i}ᶜ, if b j = t then (adj.count j : ℝ) else 0,
      (adj.count i : ℝ)) := by
  unfold ncVal
  rw [nc_foldl]
  simp

private noncomputable def powVal (L : ℕ) (k : ℝ) : ℕ → ℝ :=
  (List.range (L + 2)).foldl (fun tab j =>
    Function.update tab j (if j = 0 then 1 else tab (j - 1) * k)) (fun _ => 0)

private lemma pow_foldl (k : ℝ) (m j : ℕ) :
    (List.range m).foldl (fun tab j =>
      Function.update tab j (if j = 0 then 1 else tab (j - 1) * k)) (fun _ => (0 : ℝ)) j =
      if j < m then k ^ j else 0 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hj : j = m
    · subst hj
      rw [Function.update_self, ite_eq_left (Nat.lt_succ_self j)]
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · simp [h0]
      · rw [ite_eq_right (by omega), ih, ite_eq_left (by omega)]
        rw [← pow_succ]
        congr 1
        omega
    · rw [Function.update_of_ne hj, ih]
      by_cases hlt : j < m
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

private lemma runs_powTable (L : ℕ) (k : ℝ) : Runs (powTable L k) (powVal L k) (L + 2) := by
  unfold powTable powVal
  exact (runs_foldlM _ _ (fun _ => 1) _ (fun a x _ => runs_step _) _).congr rfl
    (by rw [sum_map_const, List.length_range, mul_one])

private lemma powVal_eq (L : ℕ) (k : ℝ) {j : ℕ} (hj : j ≤ L + 1) : powVal L k j = k ^ j := by
  unfold powVal
  rw [pow_foldl, ite_eq_left (by omega)]

/-! ### The statistics after a move -/

/-- Moving `i` to block `s` changes a sum over block `t` by the term of `i`. -/
private lemma sum_update_filter (b : V → Fin B) (i : V) (s t : Fin B) (w : V → ℝ) :
    ∑ x with Function.update b i s x = t, w x =
      ∑ x with b x = t, w x - (if b i = t then w i else 0) + (if s = t then w i else 0) := by
  rw [sum_filter, sum_filter, Fintype.sum_eq_add_sum_compl i,
    Fintype.sum_eq_add_sum_compl i (fun x => if b x = t then w x else 0), Function.update_self]
  have : ∑ x ∈ ({i}ᶜ : Finset V), (if Function.update b i s x = t then w x else 0) =
      ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t then w x else 0) :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (by simpa using hx)]
  rw [this]
  ring

omit [DecidableEq V] in
private lemma blockSize_eq (b : V → Fin B) (t : Fin B) :
    (blockSize b t : ℝ) = ∑ x with b x = t, (1 : ℝ) := by
  simp [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [DecidableEq V] in
private lemma partitionBlockDegree_eq (A : V → V → ℕ) (b : V → Fin B) (t : Fin B) :
    partitionBlockDegree A b t = ∑ x with b x = t, (matrixDegree A x : ℝ) := by
  unfold partitionBlockDegree blockEdges matrixDegree
  push_cast
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  split_ifs with hx
  · refine sum_congr rfl fun y _ => ?_
    simp [hx]
  · simp [hx]

private lemma matrixDegree_eq_length (A : V → V → ℕ) (i : V) (adj : List V)
    (hadj : ∀ j, adj.count j = A i j) : matrixDegree A i = adj.length := by
  unfold matrixDegree
  simp_rw [← hadj]
  have := Multiset.sum_count_eq_card (s := (univ : Finset V)) (m := (adj : Multiset V)) (by simp)
  simpa using this

/-- `e_tu` split by whether its endpoints are the vertex `i`. -/
private lemma blockEdges_split (A : V → V → ℕ) (b : V → Fin B) (i : V) (t u : Fin B) :
    (blockEdges b A t u : ℝ) =
      ∑ x ∈ ({i}ᶜ : Finset V), ∑ y ∈ ({i}ᶜ : Finset V),
          (if b x = t ∧ b y = u then (A x y : ℝ) else 0) +
        ((if b i = t then ∑ y ∈ ({i}ᶜ : Finset V), (if b y = u then (A i y : ℝ) else 0) else 0) +
        (if b i = u then ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t then (A x i : ℝ) else 0) else 0) +
        (if b i = t ∧ b i = u then (A i i : ℝ) else 0)) := by
  unfold blockEdges
  push_cast
  simp_rw [Fintype.sum_eq_add_sum_compl i]
  rw [sum_add_distrib]
  have k1 : ∑ y ∈ ({i}ᶜ : Finset V), (if b i = t ∧ b y = u then (A i y : ℝ) else 0) =
      if b i = t then ∑ y ∈ ({i}ᶜ : Finset V), (if b y = u then (A i y : ℝ) else 0) else 0 := by
    split_ifs with h <;> simp [h]
  have k2 : ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t ∧ b i = u then (A x i : ℝ) else 0) =
      if b i = u then ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t then (A x i : ℝ) else 0) else 0 := by
    split_ifs with h <;> simp [h]
  rw [k1, k2]
  ring

private lemma blockEdges_update (A : V → V → ℕ) (b : V → Fin B) (i : V) (s t u : Fin B) :
    (blockEdges (Function.update b i s) A t u : ℝ) =
      ∑ x ∈ ({i}ᶜ : Finset V), ∑ y ∈ ({i}ᶜ : Finset V),
          (if b x = t ∧ b y = u then (A x y : ℝ) else 0) +
        ((if s = t then ∑ y ∈ ({i}ᶜ : Finset V), (if b y = u then (A i y : ℝ) else 0) else 0) +
        (if s = u then ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t then (A x i : ℝ) else 0) else 0) +
        (if s = t ∧ s = u then (A i i : ℝ) else 0)) := by
  have h : ∀ x ∈ ({i}ᶜ : Finset V), Function.update b i s x = b x := fun x hx =>
    Function.update_of_ne (by simpa using hx) _ _
  have e1 : ∑ x ∈ ({i}ᶜ : Finset V), ∑ y ∈ ({i}ᶜ : Finset V),
      (if Function.update b i s x = t ∧ Function.update b i s y = u then (A x y : ℝ) else 0) =
      ∑ x ∈ ({i}ᶜ : Finset V), ∑ y ∈ ({i}ᶜ : Finset V),
        (if b x = t ∧ b y = u then (A x y : ℝ) else 0) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [h x hx, h y hy]
  have e2 : ∀ u, ∑ y ∈ ({i}ᶜ : Finset V),
      (if Function.update b i s y = u then (A i y : ℝ) else 0) =
      ∑ y ∈ ({i}ᶜ : Finset V), (if b y = u then (A i y : ℝ) else 0) := fun u =>
    sum_congr rfl fun y hy => by rw [h y hy]
  have e3 : ∑ x ∈ ({i}ᶜ : Finset V),
      (if Function.update b i s x = t then (A x i : ℝ) else 0) =
      ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t then (A x i : ℝ) else 0) :=
    sum_congr rfl fun x hx => by rw [h x hx]
  rw [blockEdges_split A _ i, Function.update_self, e1, e2, e3]

omit [Fintype V] [DecidableEq V] in
private lemma movedEdges_eq (st : BlockStats B) {r s : Fin B} (hrs : r ≠ s) (c : Fin B → ℝ)
    (a : ℝ) (hsym : st.e s r = st.e r s) (t u : Fin B) :
    movedEdges st r s c a t u = st.e t u -
      ((if r = t then c u else 0) + (if r = u then c t else 0) +
        (if r = t ∧ r = u then a else 0)) +
      ((if s = t then c u else 0) + (if s = u then c t else 0) +
        (if s = t ∧ s = u then a else 0)) := by
  unfold movedEdges
  by_cases h1 : t = r <;> by_cases h2 : u = r <;> by_cases h3 : t = s <;> by_cases h4 : u = s <;>
    subst_vars <;> simp_all [eq_comm] <;> ring

omit [DecidableEq V] in
private lemma blockEdges_symm (A : V → V → ℕ) (hA : ∀ i j, A i j = A j i) (b : V → Fin B)
    (t u : Fin B) : blockEdges b A t u = blockEdges b A u t := by
  unfold blockEdges
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hA]
  exact if_congr and_comm rfl rfl

omit [Fintype V] [DecidableEq V] in
private lemma ite_comm_zero (p q : Fin B) (x : ℝ) :
    (if p = q then x else 0) = if q = p then x else 0 := by
  by_cases h : p = q
  · simp [h]
  · simp [h, Ne.symm h]

/-- `st` and `st'` agree on the statistics that Eq. (60) reads: `e_rs`, `e_r`, `n_r` and the
moments of order at most `J`. -/
def BlockStats.AgreeUpTo (J : ℕ) (st st' : BlockStats B) : Prop :=
  st.e = st'.e ∧ st.deg = st'.deg ∧ st.size = st'.size ∧
    ∀ t j, j ≤ J → st.mom t j = st'.mom t j

/-- The statistics updated from the neighbour counts and the table of powers are those of the
partition after the move, with the moments of order at most `L + 1`. -/
private lemma movedStats_agree (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) {s : Fin B} (hs : b i ≠ s) :
    BlockStats.AgreeUpTo (L + 1)
      (movedStats (statsOf A b) (b i) s (ncVal b i adj).1 (ncVal b i adj).2
        (powVal L adj.length)) (statsOf A (Function.update b i s)) := by
  have hk : (matrixDegree A i : ℝ) = (adj.length : ℝ) := by
    rw [matrixDegree_eq_length A i adj hadj]
  have hc : ∀ t, (ncVal b i adj).1 t =
      ∑ y ∈ ({i}ᶜ : Finset V), (if b y = t then (A i y : ℝ) else 0) := by
    intro t
    rw [ncVal_eq]
    simp only [hadj]
  have hc' : ∀ t, ∑ x ∈ ({i}ᶜ : Finset V), (if b x = t then (A x i : ℝ) else 0) =
      (ncVal b i adj).1 t := by
    intro t
    rw [hc]
    refine sum_congr rfl fun x _ => ?_
    rw [hA.1 x i]
  have ha : (ncVal b i adj).2 = (A i i : ℝ) := by
    rw [ncVal_eq, hadj]
  have hsym : (statsOf A b).e s (b i) = (statsOf A b).e (b i) s := by
    simp only [statsOf]
    exact_mod_cast blockEdges_symm A hA.1 b s (b i)
  refine ⟨funext fun t => funext fun u => ?_, funext fun t => ?_, funext fun t => ?_, ?_⟩
  · simp only [movedStats]
    rw [movedEdges_eq _ hs _ _ hsym t u]
    simp only [statsOf]
    rw [blockEdges_update, blockEdges_split A b i t u, hc', ← hc u, ha]
    ring
  · simp only [movedStats, statsOf]
    rw [partitionBlockDegree_eq, partitionBlockDegree_eq, sum_update_filter,
      powVal_eq L _ (by omega), pow_one, hk, ite_comm_zero t, ite_comm_zero t]
  · simp only [movedStats, statsOf]
    rw [blockSize_eq, blockSize_eq, sum_update_filter, ite_comm_zero t, ite_comm_zero t]
  · intro t j hj
    simp only [movedStats, statsOf]
    rw [sum_update_filter, powVal_eq L _ hj, hk, ite_comm_zero t, ite_comm_zero t]

/-! ### Eq. (60) as a sum over pairs of blocks -/

/-- The term of the pair `x` of blocks in Eq. (60), from the statistics `st`. -/
private noncomputable def pairOf (L : ℕ) (st : BlockStats B) (x : Fin B × Fin B) : ℝ :=
  pairVal L (st.e x.1 x.2) (st.deg x.1) (st.deg x.2) (st.size x.1) (st.size x.2) (st.mom x.1)
    (st.mom x.2)

private lemma pairOf_congr (L : ℕ) {st st' : BlockStats B} (h : BlockStats.AgreeUpTo (L + 1) st st')
    (x : Fin B × Fin B) : pairOf L st x = pairOf L st' x := by
  obtain ⟨he, hd, hs, hm⟩ := h
  unfold pairOf pairVal
  rw [he, hd, hs]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl : l + 2 ≤ L + 1 := by simp at hl; omega
  rw [hm x.1 (l + 2) hl, hm x.2 (l + 2) hl]

private lemma pairOf_moved_off (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ)
    (a : ℝ) (kp : ℕ → ℝ) {t u : Fin B} (h1 : t ≠ r) (h2 : t ≠ s) (h3 : u ≠ r) (h4 : u ≠ s) :
    pairOf L (movedStats st r s c a kp) (t, u) = pairOf L st (t, u) := by
  simp [pairOf, movedStats, movedEdges, h1, h2, h3, h4]

omit [DecidableEq V] in
private lemma logLikelihood_eq_sum (A : V → V → ℕ) (b : V → Fin B) (L : ℕ) :
    logLikelihood A b L = ∑ t, ∑ u, pairOf L (statsOf A b) (t, u) := by
  unfold logLikelihood pairOf pairVal statsOf blockDegreeMoment
  simp only
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

private lemma sum_flatMap_map {α β : Type} (l : List α) (f : α → List β) (G : β → ℝ) :
    ((l.flatMap f).map G).sum = (l.map fun a => ((f a).map G).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

/-- A function of the pairs of blocks that vanishes off the pairs meeting `r` or `s` sums to the
same over `affectedPairs r s` as over all pairs. -/
private lemma sum_affectedPairs {r s : Fin B} (hrs : r ≠ s) (G : Fin B × Fin B → ℝ)
    (hG : ∀ t u, t ≠ r → t ≠ s → u ≠ r → u ≠ s → G (t, u) = 0) :
    ((affectedPairs r s).map G).sum = ∑ t, ∑ u, G (t, u) := by
  unfold affectedPairs
  rw [sum_flatMap_map, ← Fin.sum_univ_def]
  have hrow : ∀ t, t ≠ r → t ≠ s → ∑ u, G (t, u) = G (t, r) + G (t, s) := by
    intro t ht1 ht2
    rw [show ∑ u, G (t, u) = ∑ u, ((if r = u then G (t, r) else 0) +
        (if s = u then G (t, s) else 0)) from sum_congr rfl fun u _ => ?_, sum_add_distrib,
      sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
    by_cases h1 : r = u
    · subst h1; simp [Ne.symm hrs]
    · by_cases h2 : s = u
      · subst h2; simp [h1]
      · rw [ite_eq_right h1, ite_eq_right h2, hG t u ht1 ht2 (Ne.symm h1) (Ne.symm h2), add_zero]
  have hsplit : ∀ t, ∑ u, G (t, u) = (if t = r then ∑ u, G (r, u) else 0) +
      (if t = s then ∑ u, G (s, u) else 0) +
      (if t ≠ r ∧ t ≠ s then G (t, r) + G (t, s) else 0) := by
    intro t
    by_cases h1 : t = r
    · subst h1; simp [hrs]
    · by_cases h2 : t = s
      · subst h2; simp [h1]
      · simp [h1, h2, hrow t h1 h2]
  rw [sum_congr rfl fun t _ => hsplit t, sum_add_distrib, sum_add_distrib, sum_ite_eq',
    sum_ite_eq', ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t ≠ r ∧ t ≠ s
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-! ### The change of Eq. (60) -/

/-- The value of `deltaL`. -/
private noncomputable def dVal (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ)
    (kp : ℕ → ℝ) : ℝ :=
  if r = s then 0 else
    ((affectedPairs r s).map fun x => pairOf L (movedStats st r s c a kp) x - pairOf L st x).sum

/-- The number of steps of `deltaL`. -/
private def dCost (L : ℕ) (r s : Fin B) : ℕ :=
  if r = s then 0 else (affectedPairs r s).length * (2 * L + 3)

/-- `deltaL` evaluates two pair terms (`L + 1` steps each) and one addition for each pair of
`affectedPairs`. -/
private lemma runs_deltaL (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ)
    (kp : ℕ → ℝ) : Runs (deltaL L st r s c a kp) (dVal L st r s c a kp) (dCost L r s) := by
  unfold deltaL dVal dCost
  split_ifs with h
  · exact runs_pure _
  · refine (runs_foldlM _
      (fun acc x => acc + (pairOf L (movedStats st r s c a kp) x - pairOf L st x))
      (fun _ => 2 * L + 3) _ (fun acc x _ => ?_) 0).congr ?_ ?_
    · exact runs_bind (runs_pairTerm _ _ _ _ _ _ _ _)
        (runs_bind (runs_pairTerm _ _ _ _ _ _ _ _) (runs_step _) rfl) (by omega)
    · rw [foldl_add_eq_sum, zero_add]
    · rw [sum_map_const]

/-- The change computed from the statistics is the change of Eq. (60). -/
theorem deltaL_correct (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) (s : Fin B) :
    (deltaL L (statsOf A b) (b i) s ((neighborCounts b i adj).run' 0).1
        ((neighborCounts b i adj).run' 0).2 ((powTable L adj.length).run' 0)).run' 0 =
      logLikelihood A (Function.update b i s) L - logLikelihood A b L := by
  rw [(runs_neighborCounts b i adj).run' 0, (runs_powTable L _).run' 0,
    (runs_deltaL _ _ _ _ _ _ _).run' 0]
  change @Eq ℝ _ _
  unfold dVal
  by_cases hs : b i = s
  · rw [ite_eq_left hs, ← hs, Function.update_eq_self, sub_self]
  -- The pairs of blocks that meet neither `b i` nor `s` have the same term before and after the
  -- move, so the sum over `affectedPairs` is the sum over all pairs of the change of the term.
  · rw [ite_eq_right hs, sum_affectedPairs hs, logLikelihood_eq_sum, logLikelihood_eq_sum,
      ← sum_sub_distrib]
    · refine sum_congr rfl fun t _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [pairOf_congr L (movedStats_agree A hA b i adj hadj L hs)]
    · intro t u h1 h2 h3 h4
      rw [pairOf_moved_off L _ _ _ _ _ _ h1 h2 h3 h4, sub_self]

/-! ### The greedy update -/

private lemma sum_map_le {β : Type} (l : List β) (f : β → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    omega

/-- Each block `t` contributes at most four pairs to `affectedPairs r s`. -/
private lemma length_affectedPairs (r s : Fin B) : (affectedPairs r s).length ≤ 4 * B := by
  unfold affectedPairs
  rw [List.length_flatMap]
  calc _ ≤ (List.finRange B).length * 4 := sum_map_le _ _ _ fun t _ => by split_ifs <;> simp
    _ = 4 * B := by rw [List.length_finRange, Nat.mul_comm]

private lemma dCost_le (L : ℕ) (r s : Fin B) : dCost L r s ≤ 4 * B * (2 * L + 3) := by
  unfold dCost
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul_right _ (length_affectedPairs r s)

private lemma runs_writeStats (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ)
    (a : ℝ) (kp : ℕ → ℝ) :
    Runs (writeStats L st r s c a kp) (if r = s then st else movedStats st r s c a kp)
      (4 * B + 2 * (L + 4)) := by
  unfold writeStats
  exact runs_bind (runs_forM _) (runs_pure _) (by simp)

/-- The pair (block, change of Eq. (60)) kept by the greedy update. -/
private noncomputable def bestVal (L : ℕ) (st : BlockStats B) (b : V → Fin B) (i : V)
    (adj : List V) : Fin B × ℝ :=
  (List.finRange B).foldl (fun best s =>
    if best.2 < dVal L st (b i) s (ncVal b i adj).1 (ncVal b i adj).2 (powVal L adj.length)
    then (s, dVal L st (b i) s (ncVal b i adj).1 (ncVal b i adj).2 (powVal L adj.length))
    else best) (b i, 0)

omit [Fintype V] in
/-- The greedy update reads the adjacency list (`k` steps), builds the table of powers (`L + 2`),
evaluates `deltaL` and compares for each candidate block, and writes the statistics
(`4 B + 2 (L + 4)`). -/
private lemma runs_greedyMove (L : ℕ) (st : BlockStats B) (b : V → Fin B) (i : V)
    (adj : List V) :
    Runs (greedyMove L st b i adj)
      ((bestVal L st b i adj).1, if b i = (bestVal L st b i adj).1 then st else
        movedStats st (b i) (bestVal L st b i adj).1 (ncVal b i adj).1 (ncVal b i adj).2
          (powVal L adj.length))
      (adj.length + ((L + 2) + (((List.finRange B).map fun s => dCost L (b i) s + 1).sum +
        ((4 * B + 2 * (L + 4)) + 0)))) := by
  unfold greedyMove
  exact runs_bind (runs_neighborCounts b i adj) (runs_bind (runs_powTable L _)
    (runs_bind (runs_foldlM _ (fun best s =>
      if best.2 < dVal L st (b i) s (ncVal b i adj).1 (ncVal b i adj).2 (powVal L adj.length)
      then (s, dVal L st (b i) s (ncVal b i adj).1 (ncVal b i adj).2 (powVal L adj.length))
      else best) (fun s => dCost L (b i) s + 1) _
      (fun best s _ => runs_bind (runs_deltaL _ _ _ _ _ _ _) (runs_step _) rfl) _)
      (runs_bind (runs_writeStats _ _ _ _ _ _ _) (runs_pure _) rfl) rfl) rfl) rfl

/-- The fold of the greedy update keeps a candidate with the largest change. -/
private lemma fold_best (D : Fin B → ℝ) (l : List (Fin B)) (init : Fin B × ℝ)
    (hinit : init.2 = D init.1) :
    (l.foldl (fun best s => if best.2 < D s then (s, D s) else best) init).2 =
        D (l.foldl (fun best s => if best.2 < D s then (s, D s) else best) init).1 ∧
      init.2 ≤ (l.foldl (fun best s => if best.2 < D s then (s, D s) else best) init).2 ∧
      ∀ s ∈ l, D s ≤ (l.foldl (fun best s => if best.2 < D s then (s, D s) else best) init).2 := by
  induction l generalizing init with
  | nil => simp [hinit]
  | cons x l ih =>
    simp only [List.foldl_cons]
    have h' : (if init.2 < D x then (x, D x) else init).2 =
        D (if init.2 < D x then (x, D x) else init).1 := by
      split_ifs <;> simp [hinit]
    have hle : init.2 ≤ (if init.2 < D x then (x, D x) else init).2 := by
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have hx : D x ≤ (if init.2 < D x then (x, D x) else init).2 := by
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    obtain ⟨h1, h2, h3⟩ := ih _ h'
    refine ⟨h1, hle.trans h2, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hx.trans h2
    · exact h3 s hs

/-- The greedy update moves the vertex to a block that maximizes Eq. (60). -/
private theorem greedy_greedyMove_max (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) (s : Fin B) :
    logLikelihood A (Function.update b i s) L ≤
      logLikelihood A (Function.update b i ((greedyMove L (statsOf A b) b i adj).run' 0).1) L := by
  have hD : ∀ t, dVal L (statsOf A b) (b i) t (ncVal b i adj).1 (ncVal b i adj).2
      (powVal L adj.length) = logLikelihood A (Function.update b i t) L - logLikelihood A b L := by
    intro t
    have := deltaL_correct A hA b i adj hadj L t
    rwa [(runs_neighborCounts b i adj).run' 0, (runs_powTable L _).run' 0,
      (runs_deltaL _ _ _ _ _ _ _).run' 0] at this
  obtain ⟨h1, -, h3⟩ := fold_best (fun t => dVal L (statsOf A b) (b i) t (ncVal b i adj).1
    (ncVal b i adj).2 (powVal L adj.length)) (List.finRange B) (b i, 0) (by simp [dVal])
  have hs := h3 s (List.mem_finRange s)
  rw [h1, hD, hD] at hs
  rw [(runs_greedyMove L (statsOf A b) b i adj).run' 0]
  unfold bestVal
  linarith

/-- The statistics returned by the greedy update are those of the new partition, on the
components that Eq. (60) reads: `e_rs`, `e_r`, `n_r` and the moments of order at most `L + 1`. -/
private theorem greedy_greedyMove_stats (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) :
    BlockStats.AgreeUpTo (L + 1) ((greedyMove L (statsOf A b) b i adj).run' 0).2
      (statsOf A (Function.update b i ((greedyMove L (statsOf A b) b i adj).run' 0).1)) := by
  rw [(runs_greedyMove L (statsOf A b) b i adj).run' 0]
  dsimp only
  split_ifs with h
  · rw [← h, Function.update_eq_self]
    exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
  · exact movedStats_agree A hA b i adj hadj L h

/-- The greedy update moves the vertex to a block that maximizes Eq. (60), and returns the
statistics of the new partition that Eq. (60) reads (`e_rs`, `e_r`, `n_r` and the moments of order
at most `L + 1`). -/
theorem greedyMove_spec (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) :
    (∀ s, logLikelihood A (Function.update b i s) L ≤
      logLikelihood A (Function.update b i ((greedyMove L (statsOf A b) b i adj).run' 0).1) L) ∧
    BlockStats.AgreeUpTo (L + 1) ((greedyMove L (statsOf A b) b i adj).run' 0).2
      (statsOf A (Function.update b i ((greedyMove L (statsOf A b) b i adj).run' 0).1)) :=
  ⟨greedy_greedyMove_max A hA b i adj hadj L, greedy_greedyMove_stats A hA b i adj hadj L⟩

/-- The greedy update of a vertex of degree `k` takes `O(B (B (L + 1) + k))` steps
(`claim:greedy_cost`), with a constant that depends on nothing. -/
theorem greedyMove_cost :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (B L : ℕ) (st : BlockStats B)
      (b : V → Fin B) (i : V) (adj : List V),
      ((greedyMove L st b i adj).run 0).2 ≤ C * B * (B * (L + 1) + adj.length) := by
  refine ⟨27, fun V _ _ B L st b i adj => ?_⟩
  -- `k + (L + 2) + ∑_s (deltaL + 1) + 4 B + 2 (L + 4)` steps, with at most `4 B (2 L + 3)` steps
  -- for each `deltaL`, and `B ≥ 1` since `b i : Fin B`.
  rw [(runs_greedyMove L st b i adj).run_snd]
  have hB : 1 ≤ B := Nat.one_le_of_lt (b i).isLt
  have hS := sum_map_le (List.finRange B) (fun s => dCost L (b i) s + 1)
    (4 * B * (2 * L + 3) + 1) fun s _ => Nat.add_le_add_right (dCost_le L (b i) s) 1
  rw [List.length_finRange] at hS
  have h1 : B ≤ B * B := Nat.le_mul_of_pos_left B hB
  have h2 : 1 ≤ B * B := hB.trans h1
  have h3 : L ≤ B * B * L := Nat.le_mul_of_pos_left L h2
  have h4 : adj.length ≤ B * adj.length := Nat.le_mul_of_pos_left _ hB
  nlinarith

end Peixoto2012
