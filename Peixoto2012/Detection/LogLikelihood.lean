module

public import Peixoto2012.SimpleGraphs.SoftDegree
public import Mathlib.Data.Sym.Card

/-! # Sec. VI: the log-likelihood of blockmodel detection

The graph is given by its matrix of edge counts `A` (`A i i` twice the self-loops), the partition
by `b : V → β`; the degrees are `k_i = ∑_j A_ij`, and `e_rs`, `n_r`, `e_r = ∑_s e_rs` and the
moments `⟨k^j⟩_r = ∑_{i ∈ r} k_i^j / n_r` are those of the partition.

* Eq. (60): the log-likelihood with `L` terms of the series, and its relation to Eq. (16): it is
  `-2` times (16), with the series cut at `L`, plus a quantity that depends on the degrees only;
* with `L = 0` it is `∑_rs e_rs ln (e_rs / (e_r e_s))`, the objective of Karrer and Newman;
* its maximum does not decrease with `B`, and with one vertex per block the block counts are the
  adjacency matrix;
* relabelling the blocks does not change it (the label swaps of Sec. VI B);
* with blocks of vertices of one degree each, the classical limit (15) is exact and (16) is (10);
* Eq. (63), the mutual information, and the first term of (60) in its terms;
* the parameters of the full degree-corrected model (Sec. VI B). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The degree `k_i = ∑_j A_ij`. -/
def matrixDegree (A : V → V → ℕ) (i : V) : ℕ := ∑ j, A i j

/-- `⟨k^j⟩_r = ∑_{i ∈ r} k_i^j / n_r`. -/
noncomputable def blockDegreeMoment (A : V → V → ℕ) (b : V → β) (r : β) (j : ℕ) : ℝ :=
  (∑ i with b i = r, (matrixDegree A i : ℝ) ^ j) / blockSize b r

/-- `e_r = ∑_s e_rs` of the partition `b`. -/
noncomputable def partitionBlockDegree (A : V → V → ℕ) (b : V → β) (r : β) : ℝ :=
  ∑ s, (blockEdges b A r s : ℝ)

/-- **Eq. (60)** (`eq:L`): `L(G | {b_i}) = ∑_rs e_rs ln (e_rs / (e_r e_s)) + ∑_rs n_r n_s
∑_{l=1}^{L} (e_rs / (e_r e_s))^{l+1} ⟨k^{l+1}⟩_r ⟨k^{l+1}⟩_s / (l (l+1))`. -/
noncomputable def logLikelihood (A : V → V → ℕ) (b : V → β) (L : ℕ) : ℝ :=
  ∑ r, ∑ s, (blockEdges b A r s : ℝ) *
      log (blockEdges b A r s / (partitionBlockDegree A b r * partitionBlockDegree A b s)) +
    ∑ r, ∑ s, (blockSize b r * blockSize b s : ℝ) *
      ∑ l ∈ range L, ((blockEdges b A r s : ℝ) /
          (partitionBlockDegree A b r * partitionBlockDegree A b s)) ^ (l + 2) *
        blockDegreeMoment A b r (l + 2) * blockDegreeMoment A b s (l + 2) / ((l + 1) * (l + 2))

/-- The right-hand side of Eq. (16) with its series cut after `L` terms. -/
noncomputable def softSimpleClassicalTrunc {K : Type*} [Fintype K] (L : ℕ) (κ : K → ℝ)
    (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) -
    (1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑ l ∈ range L, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))

omit [DecidableEq V] in
/-- `∑_rs f_rs ∑_{i ∈ r} ∑_{j ∈ s} g_ij = ∑_ij f_{b_i b_j} g_ij`: a sum over pairs of vertices
grouped by the pair of their blocks. -/
private theorem ll_regroup (b : V → β) (g : V → V → ℝ) (f : β → β → ℝ) :
    ∑ r, ∑ s, f r s * ∑ i, ∑ j, (if b i = r ∧ b j = s then g i j else 0) =
      ∑ i, ∑ j, f (b i) (b j) * g i j := by
  simp only [mul_sum]
  calc ∑ r, ∑ s, ∑ i, ∑ j, f r s * (if b i = r ∧ b j = s then g i j else 0)
      = ∑ r, ∑ i, ∑ s, ∑ j, f r s * (if b i = r ∧ b j = s then g i j else 0) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, f r s * (if b i = r ∧ b j = s then g i j else 0) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ r, ∑ j, ∑ s, f r s * (if b i = r ∧ b j = s then g i j else 0) := sum_comm
    _ = ∑ i, ∑ j, ∑ r, ∑ s, f r s * (if b i = r ∧ b j = s then g i j else 0) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, f (b i) (b j) * g i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_eq_single (b i), Fintype.sum_eq_single (b j)]
        · simp
        · intro s hs; simp [Ne.symm hs]
        · intro r hr; exact sum_eq_zero fun s _ => by simp [Ne.symm hr]

omit [DecidableEq V] [Fintype β] in
/-- The block counts as a real double sum. -/
private theorem ll_blockEdges_cast (A : V → V → ℕ) (b : V → β) (r s : β) :
    (blockEdges b A r s : ℝ) = ∑ i, ∑ j, if b i = r ∧ b j = s then (A i j : ℝ) else 0 := by
  simp [blockEdges, Nat.cast_sum, Nat.cast_ite]

omit [DecidableEq V] in
/-- `∑_rs e_rs = ∑_i k_i`. -/
private theorem ll_sum_blockEdges (A : V → V → ℕ) (b : V → β) :
    ∑ r, ∑ s, (blockEdges b A r s : ℝ) = ∑ i, (matrixDegree A i : ℝ) := by
  have h := ll_regroup b (fun i j => (A i j : ℝ)) (fun _ _ => 1)
  simp only [one_mul] at h
  simp only [ll_blockEdges_cast, h, matrixDegree, Nat.cast_sum]

omit [DecidableEq V] [Fintype β] in
/-- `n_r = #{i | b_i = r}`. -/
private theorem ll_blockSize_eq (b : V → β) (r : β) : blockSize b r = #{i | b i = r} := by
  rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

section Relabel

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {f : β → γ}

omit [DecidableEq V] [Fintype β] [Fintype γ] in
private theorem ll_blockEdges_comp (A : V → V → ℕ) (b : V → β) (hf : Function.Injective f)
    (r s : β) : blockEdges (fun i => f (b i)) A (f r) (f s) = blockEdges b A r s := by
  simp [blockEdges, hf.eq_iff]

omit [DecidableEq V] [Fintype β] [DecidableEq β] [Fintype γ] in
private theorem ll_blockEdges_comp_left (A : V → V → ℕ) (b : V → β) {t : γ}
    (ht : t ∉ Set.range f) (u : γ) : blockEdges (fun i => f (b i)) A t u = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right fun h => ht ⟨b i, h.1⟩

omit [DecidableEq V] [Fintype β] [DecidableEq β] [Fintype γ] in
private theorem ll_blockEdges_comp_right (A : V → V → ℕ) (b : V → β) {u : γ}
    (hu : u ∉ Set.range f) (t : γ) : blockEdges (fun i => f (b i)) A t u = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right fun h => hu ⟨b j, h.2⟩

omit [DecidableEq V] [Fintype β] [Fintype γ] in
private theorem ll_blockSize_comp (b : V → β) (hf : Function.Injective f) (r : β) :
    blockSize (fun i => f (b i)) (f r) = blockSize b r := by
  simp [ll_blockSize_eq, hf.eq_iff]

omit [DecidableEq V] [Fintype β] [DecidableEq β] [Fintype γ] in
private theorem ll_blockSize_comp_of_not_mem (b : V → β) {t : γ} (ht : t ∉ Set.range f) :
    blockSize (fun i => f (b i)) t = 0 := by
  rw [ll_blockSize_eq, card_eq_zero, filter_eq_empty_iff]
  exact fun i _ h => ht ⟨b i, h⟩

omit [DecidableEq β] [DecidableEq γ] in
/-- A double sum over `γ` of a function that vanishes off `f(β) × f(β)` is the double sum over
`β` of its values at the images. -/
private theorem ll_sum_sum_comp (hf : Function.Injective f) (T : γ → γ → ℝ)
    (hT : ∀ t u, (t ∉ Set.range f ∨ u ∉ Set.range f) → T t u = 0) :
    ∑ t, ∑ u, T t u = ∑ r, ∑ s, T (f r) (f s) := by
  rw [← Fintype.sum_of_injective f hf (fun r => ∑ u, T (f r) u) (fun t => ∑ u, T t u)
    (fun t ht => sum_eq_zero fun u _ => hT t u (Or.inl ht)) (fun _ => rfl)]
  refine sum_congr rfl fun r _ => ?_
  exact (Fintype.sum_of_injective f hf _ _ (fun u hu => hT _ u (Or.inr hu)) (fun _ => rfl)).symm

omit [DecidableEq V] in
/-- The log-likelihood (60) is unchanged by an injective relabelling of the blocks. -/
private theorem ll_logLikelihood_comp (A : V → V → ℕ) (b : V → β) (hf : Function.Injective f)
    (L : ℕ) : logLikelihood A (fun i => f (b i)) L = logLikelihood A b L := by
  have hE := ll_blockEdges_comp A b hf
  have hN := ll_blockSize_comp b hf
  have hD : ∀ r, partitionBlockDegree A (fun i => f (b i)) (f r) = partitionBlockDegree A b r :=
    fun r => by
      unfold partitionBlockDegree
      rw [← Fintype.sum_of_injective f hf (fun s => (blockEdges b A r s : ℝ))
        (fun u => (blockEdges (fun i => f (b i)) A (f r) u : ℝ))
        (fun u hu => by simp [ll_blockEdges_comp_right A b hu]) (fun s => by rw [hE])]
  have hM : ∀ r j, blockDegreeMoment A (fun i => f (b i)) (f r) j = blockDegreeMoment A b r j :=
    fun r j => by simp [blockDegreeMoment, hN, hf.eq_iff]
  unfold logLikelihood
  rw [ll_sum_sum_comp hf, ll_sum_sum_comp hf]
  · simp only [hE, hN, hD, hM]
  · rintro t u (h | h)
    · simp [ll_blockSize_comp_of_not_mem b h]
    · simp [ll_blockSize_comp_of_not_mem b h]
  · rintro t u (h | h)
    · simp [ll_blockEdges_comp_left A b h]
    · simp [ll_blockEdges_comp_right A b h]

end Relabel

omit [DecidableEq β] in
/-- The right-hand side of Eq. (16) with its series cut after `L` terms tends to the right-hand side
of Eq. (16) as `L` grows, when the series of every pair of blocks converges (Eq. (19)). -/
theorem tendsto_softSimpleClassicalTrunc {K : Type*} [Fintype K] (κ : K → ℝ) (n : β × K → ℝ)
    (e : β → β → ℝ)
    (hsum : ∀ r s, Summable (fun l : ℕ => (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)))) :
    Filter.Tendsto (fun L => softSimpleClassicalTrunc L κ n e) Filter.atTop
      (nhds (softSimpleClassical κ n e)) := by
  unfold softSimpleClassicalTrunc softSimpleClassical
  refine tendsto_const_nhds.sub ?_ |>.congr' (Filter.Eventually.of_forall fun L => rfl)
  refine tendsto_const_nhds.mul ?_
  refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ?_
  exact tendsto_const_nhds.mul (hsum r s).hasSum.tendsto_sum_nat

omit [DecidableEq V] in
/-- **Eq. (60)** (`eq:L`), its derivation from Eq. (16): with the expected degrees equal to the
degrees (refined blocks `(r, k)`, `k ≤ D`), `L(G | {b_i}) = -2 S_16 + c(G)` with
`c(G) = ∑_i k_i - 2 ∑_i k_i ln k_i`, which depends on the degrees only. The paper writes
`L = -S` with the partition-free terms dropped; Eq. (60) is `-2 S` with them dropped. -/
theorem equation60 (A : V → V → ℕ) (b : V → β) (L D : ℕ) (hD : ∀ i, matrixDegree A i ≤ D) :
    logLikelihood A b L =
      -2 * softSimpleClassicalTrunc L (fun k : Fin (D + 1) => (k : ℝ))
          (fun a => (#{i | b i = a.1 ∧ matrixDegree A i = a.2} : ℝ))
          (fun r s => (blockEdges b A r s : ℝ)) +
        (∑ i, (matrixDegree A i : ℝ) - 2 * ∑ i, (matrixDegree A i : ℝ) * log (matrixDegree A i)) := by
  -- a sum over the degrees `k ≤ D` weighted by the refined sizes is a sum over the vertices
  have hfib : ∀ (P : V → Prop) [DecidablePred P] (F : ℕ → ℝ),
      ∑ k : Fin (D + 1), (#{i | P i ∧ matrixDegree A i = k} : ℝ) * F k =
        ∑ i with P i, F (matrixDegree A i) := by
    intro P _ F
    let g : V → Fin (D + 1) := fun i => ⟨matrixDegree A i, Nat.lt_succ_of_le (hD i)⟩
    rw [← sum_fiberwise ({i | P i} : Finset V) g]
    refine sum_congr rfl fun k _ => ?_
    rw [filter_filter]
    have hset : univ.filter (fun i => P i ∧ g i = k) =
        univ.filter (fun i => P i ∧ matrixDegree A i = k) := by
      ext i; simp [g, Fin.ext_iff]
    rw [hset, sum_congr rfl (g := fun _ => F k), sum_const, nsmul_eq_mul]
    intro i hi
    rw [(mem_filter.1 hi).2.2]
  -- `n_r` and `⟨k^j⟩_r` of the refined sizes are those of the partition
  have hcoarse : ∀ r, coarseSize (fun a : β × Fin (D + 1) =>
      (#{i | b i = a.1 ∧ matrixDegree A i = a.2} : ℝ)) r = blockSize b r := by
    intro r
    have h := hfib (fun i => b i = r) (fun _ => 1)
    simp only [mul_one] at h
    rw [coarseSize, h, ll_blockSize_eq]
    simp
  have hmom : ∀ r j, degreeMoment (fun k : Fin (D + 1) => (k : ℝ)) (fun a : β × Fin (D + 1) =>
      (#{i | b i = a.1 ∧ matrixDegree A i = a.2} : ℝ)) r j = blockDegreeMoment A b r j := by
    intro r j
    have h := hfib (fun i => b i = r) (fun d => (d : ℝ) ^ j)
    rw [degreeMoment, hcoarse, blockDegreeMoment, ← h]
  -- `∑_k N_k k ln k = ∑_i k_i ln k_i`
  have hN : ∑ k : Fin (D + 1), (∑ r, (#{i | b i = r ∧ matrixDegree A i = k} : ℝ)) * (k : ℝ) *
      log (k : ℝ) = ∑ i, (matrixDegree A i : ℝ) * log (matrixDegree A i) := by
    simp only [sum_mul]
    rw [sum_comm, ← sum_fiberwise univ b]
    refine sum_congr rfl fun r _ => ?_
    have h := hfib (fun i => b i = r) (fun d => (d : ℝ) * log d)
    simp only [← mul_assoc] at h
    exact h
  simp only [softSimpleClassicalTrunc, logLikelihood, hcoarse, hmom]
  rw [hN, ll_sum_blockEdges]
  simp only [rowSum, partitionBlockDegree]
  ring

omit [DecidableEq V] in
/-- With `L = 0` (`claim:L0_karrer`), Eq. (60) is the objective of Karrer and Newman,
`∑_rs e_rs ln (e_rs / (e_r e_s))`. -/
theorem L0_karrer (A : V → V → ℕ) (b : V → β) :
    logLikelihood A b 0 =
      ∑ r, ∑ s, (blockEdges b A r s : ℝ) *
        log (blockEdges b A r s / (partitionBlockDegree A b r * partitionBlockDegree A b s)) := by
  simp [logLikelihood]

omit [DecidableEq V] in
/-- The maximum of `L` does not decrease with `B` (`claim:L_monotone_B`): a partition into `B`
blocks is a partition into `B + 1` blocks with an empty block, with the same log-likelihood. -/
theorem L_monotone_B (A : V → V → ℕ) {B : ℕ} (b : V → Fin B) (L : ℕ) :
    logLikelihood A (fun i => Fin.castSucc (b i)) L = logLikelihood A b L :=
  ll_logLikelihood_comp A b (Fin.castSucc_injective B) L

omit [Fintype β] in
/-- With one vertex per block, the block counts are the adjacency matrix (`claim:L_monotone_B`). -/
theorem L_extreme (A : V → V → ℕ) {b : V → β} (hb : Function.Injective b) (i j : V) :
    blockEdges b A (b i) (b j) = A i j := by
  unfold blockEdges
  simp only [hb.eq_iff]
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · simp
  · intro j' hj; simp [hj]
  · intro i' hi; exact sum_eq_zero fun j' _ => by simp [hi]

omit [DecidableEq V] in
/-- Relabelling the blocks leaves the log-likelihood unchanged (`claim:label_swap`): in
particular the swaps `(r, d) ↔ (s, d)` of the auxiliary partition give equivalent block
structures. -/
theorem label_swap (A : V → V → ℕ) (b : V → β) (σ : Equiv.Perm β) (L : ℕ) :
    logLikelihood A (fun i => σ (b i)) L = logLikelihood A b L :=
  ll_logLikelihood_comp A b σ.injective L

/-- With blocks of vertices of a single degree (`claim:degree_blocks_exact`, Sec. VI B), the
classical limit (15) reproduces the block counts, `e_rs n_r n_s κ_r κ_s / (e_r e_s) = e_rs`, and
Eq. (16) is Eq. (10) exactly. The paper gives as the reason that "Eq. (17) will also hold
exactly"; what holds exactly is Eq. (15).
Proof: Eqs. (15) and (16) on refined blocks that carry one degree each. -/
theorem degree_blocks_exact {n κ : β → ℝ} {e : β → β → ℝ} (hn : ∀ r, 0 < n r)
    (hκ : ∀ r, 0 < κ r) (hsymm : ∀ r s, e r s = e s r) (he0 : ∀ r s, 0 ≤ e r s)
    (hrow : ∀ r, rowSum e r = κ r * n r) (hle : ∀ r s, e r s ≤ n r * n s) :
    (∀ r s, e r s * n r * n s * κ r * κ s / (rowSum e r * rowSum e s) = e r s) ∧
      softSimpleEntropy n e =
        (∑ r, ∑ s, e r s) / 2 - ∑ r, n r * κ r * log (κ r) -
          (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) -
          (1 / 2) * ∑ r, ∑ s, n r * n s *
            ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
              κ r ^ (l + 2) * κ s ^ (l + 2) / ((l + 1) * (l + 2)) := by
  -- the refined blocks `(r, k)` with expected degrees `κ_k`: block `r` carries only `κ_r`
  obtain ⟨n', hn'⟩ : ∃ n' : β × β → ℝ, n' = fun a => if a.2 = a.1 then n a.1 else 0 :=
    ⟨_, rfl⟩
  have hdiag : ∀ r, n' (r, r) = n r := fun r => by rw [hn']; simp
  have hoff : ∀ r k, k ≠ r → n' (r, k) = 0 := fun r k h => by rw [hn']; simp [h]
  have hrowk : ∀ r (f : β → ℝ), ∑ k, n' (r, k) * f k = n r * f r := fun r f => by
    rw [Fintype.sum_eq_single r fun k hk => by rw [hoff r k hk, zero_mul], hdiag]
  have hp : SoftParams κ n' e :=
    { size_nonneg := fun a => by
        rw [hn']; dsimp only; split_ifs
        exacts [(hn _).le, le_rfl]
      degree_pos := hκ
      symm := hsymm
      nonneg := he0
      rowSum_pos := fun r => by rw [hrow]; exact mul_pos (hκ r) (hn r)
      consistent := fun r => by
        simp only [mul_comm (κ _) (n' _)]
        rw [hrowk, hrow, mul_comm] }
  -- Eq. (19) at the labels present, `(r, κ_r)` and `(s, κ_s)`: it is `e_rs ≤ n_r n_s`
  have h19 : ∀ r s k k', 0 < n' (r, k) → 0 < n' (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s := by
    intro r s k k' hk hk'
    obtain rfl : k = r := by
      by_contra h; rw [hoff r k h] at hk; exact lt_irrefl _ hk
    obtain rfl : k' = s := by
      by_contra h; rw [hoff s k' h] at hk'; exact lt_irrefl _ hk'
    rw [hrow, hrow]
    calc e k k' * κ k * κ k' = e k k' * (κ k * κ k') := by ring
      _ ≤ n k * n k' * (κ k * κ k') :=
          mul_le_mul_of_nonneg_right (hle k k') (mul_pos (hκ k) (hκ k')).le
      _ = κ k * n k * (κ k' * n k') := by ring
  -- Eq. (13) for the classical limit (15): its only term is at `((r, κ_r), (s, κ_s))`
  obtain ⟨⟨-, h13, -⟩, -⟩ := equation15 hp
  have hx : ∀ r s, classicalLimit κ n' e (r, r) (s, s) = e r s := by
    intro r s
    have h := h13 r s
    rw [Fintype.sum_eq_single r fun k hk => sum_eq_zero fun k' _ => by
        simp [classicalLimit, hoff r k hk],
      Fintype.sum_eq_single s fun k' hk' => by simp [classicalLimit, hoff s k' hk']] at h
    exact h
  refine ⟨fun r s => ?_, ?_⟩
  · have h := hx r s
    simp only [classicalLimit, hdiag] at h
    exact h
  · -- the left side of (16): only the labels present carry vertices
    have hL : softSimpleEntropy n' (classicalLimit κ n' e) = softSimpleEntropy n e := by
      unfold softSimpleEntropy
      congr 1
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_eq_single r fun k hk => by simp [hoff r k hk], Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_eq_single s fun k' hk' => by simp [hoff s k' hk']]
      simp only [hdiag, hx]
    -- the right side of (16): `n_r`, `⟨κ^j⟩_r = κ_r^j` and `N_κ` of the refined blocks
    have hN : ∀ k, ∑ r, n' (r, k) = n k := fun k => by
      rw [Fintype.sum_eq_single k fun r hr => hoff r k (Ne.symm hr), hdiag]
    have hc : ∀ r, coarseSize n' r = n r := fun r => by
      rw [coarseSize]; simpa using hrowk r fun _ => 1
    have hm : ∀ r j, degreeMoment κ n' r j = κ r ^ j := fun r j => by
      rw [degreeMoment, hrowk, hc, mul_div_cancel_left₀ _ (hn r).ne']
    rw [← hL, equation16 hp h19]
    simp only [softSimpleClassical, hN, hc, hm]

omit [DecidableEq β] in
/-- The identity of `degree_blocks_exact` by a direct computation: each term of Eq. (10) at the
block counts, rewritten with the series of Eq. (4) and `e_r = κ_r n_r`, without the refined blocks
of Eqs. (15)-(16). A shorter argument than the paper's; `degree_blocks_exact` follows the paper. -/
theorem degree_blocks_exact_direct {n κ : β → ℝ} {e : β → β → ℝ} (hn : ∀ r, 0 < n r)
    (hκ : ∀ r, 0 < κ r) (hsymm : ∀ r s, e r s = e s r) (he0 : ∀ r s, 0 ≤ e r s)
    (hrow : ∀ r, rowSum e r = κ r * n r) (hle : ∀ r s, e r s ≤ n r * n s) :
    (∀ r s, e r s * n r * n s * κ r * κ s / (rowSum e r * rowSum e s) = e r s) ∧
      softSimpleEntropy n e =
        (∑ r, ∑ s, e r s) / 2 - ∑ r, n r * κ r * log (κ r) -
          (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) -
          (1 / 2) * ∑ r, ∑ s, n r * n s *
            ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
              κ r ^ (l + 2) * κ s ^ (l + 2) / ((l + 1) * (l + 2)) := by
  have hrow0 : ∀ r, rowSum e r ≠ 0 := fun r => by rw [hrow]; exact (mul_pos (hκ r) (hn r)).ne'
  -- with `e_r = κ_r n_r`, `e_rs κ_r κ_s / (e_r e_s) = e_rs / (n_r n_s)`
  have hx : ∀ r s, e r s / (rowSum e r * rowSum e s) * κ r * κ s = e r s / (n r * n s) := by
    intro r s
    rw [hrow, hrow]
    have := (hn r).ne'; have := (hn s).ne'; have := (hκ r).ne'; have := (hκ s).ne'
    field_simp
  refine ⟨fun r s => ?_, ?_⟩
  · rw [show e r s * n r * n s * κ r * κ s / (rowSum e r * rowSum e s) =
      e r s / (rowSum e r * rowSum e s) * κ r * κ s * (n r * n s) by ring, hx]
    exact div_mul_cancel₀ _ (mul_pos (hn r) (hn s)).ne'
  · -- each term of (10), expanded with the series (4)
    have hterm : ∀ r s, n r * n s * binEntropy (e r s / (n r * n s)) =
        e r s - e r s * log (e r s / (rowSum e r * rowSum e s)) - e r s * log (κ r) -
          e r s * log (κ s) - n r * n s * ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            κ r ^ (l + 2) * κ s ^ (l + 2) / ((l + 1) * (l + 2)) := by
      intro r s
      have hnn := mul_pos (hn r) (hn s)
      have h0 : 0 ≤ e r s / (n r * n s) := div_nonneg (he0 r s) hnn.le
      have h1 : e r s / (n r * n s) ≤ 1 := (div_le_one hnn).2 (hle r s)
      have hseries : ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * κ r ^ (l + 2) *
          κ s ^ (l + 2) / ((l + 1) * (l + 2)) =
            ∑' l : ℕ, (e r s / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2)) := by
        congr 1; funext l; rw [← hx r s, mul_pow, mul_pow]
      rw [equation4 h0 h1, hseries]
      rcases (he0 r s).eq_or_lt with h | h
      · rw [← h]; simp
      · have hq : e r s / (rowSum e r * rowSum e s) ≠ 0 :=
          div_ne_zero h.ne' (mul_ne_zero (hrow0 r) (hrow0 s))
        have hlog : log (e r s / (n r * n s)) =
            log (e r s / (rowSum e r * rowSum e s)) + log (κ r) + log (κ s) := by
          rw [← hx r s, log_mul (mul_ne_zero hq (hκ r).ne') (hκ s).ne', log_mul hq (hκ r).ne']
        have hmul : n r * n s * (e r s / (n r * n s)) = e r s := mul_div_cancel₀ _ hnn.ne'
        rw [hlog]
        linear_combination
          (1 - (log (e r s / (rowSum e r * rowSum e s)) + log (κ r) + log (κ s))) * hmul
    -- `∑_rs e_rs ln κ_r = ∑_rs e_rs ln κ_s = ∑_r n_r κ_r ln κ_r`, by the symmetry of `e`
    have hA : ∑ r, ∑ s, e r s * log (κ r) = ∑ r, n r * κ r * log (κ r) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_mul, show ∑ s, e r s = rowSum e r from rfl, hrow]
      ring
    have hB : ∑ r, ∑ s, e r s * log (κ s) = ∑ r, n r * κ r * log (κ r) := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_mul, show ∑ r, e r s = rowSum e s from sum_congr rfl fun r _ => hsymm r s, hrow]
      ring
    unfold softSimpleEntropy
    simp only [hterm, sum_sub_distrib]
    rw [hA, hB]
    ring

omit [DecidableEq β] in
/-- The full degree-corrected model (`claim:param_count`, Sec. VI B): a symmetric matrix on the
`B K` refined blocks has `B K (B K + 1) / 2` independent entries. -/
theorem param_count (K : Type*) [Fintype K] [DecidableEq K] :
    Fintype.card (Sym2 (β × K)) =
      Fintype.card β * Fintype.card K * (Fintype.card β * Fintype.card K + 1) / 2 := by
  rw [Sym2.card, Fintype.card_prod, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- **Eq. (63)** (`eq:mi`): the mutual information `∑_xy p_xy ln (p_xy / (p_x p_y))` of a joint
distribution `p` on `X × Y`. -/
noncomputable def mutualInformation {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * log (p x y / ((∑ y', p x y') * ∑ x', p x' y))

omit [DecidableEq β] in
/-- The first term of Eq. (60) has the form of the mutual information (`claim:first_term_mi`,
Sec. VI A): with
`p_rs = e_rs / 2E`, `∑_rs e_rs ln (e_rs / (e_r e_s)) = 2E (I(p) - ln 2E)`. -/
theorem first_term_mi {e : β → β → ℝ} (hsymm : ∀ r s, e r s = e s r) (he0 : ∀ r s, 0 ≤ e r s)
    (hE : 0 < ∑ r, ∑ s, e r s) :
    ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) =
      (∑ r, ∑ s, e r s) *
        (mutualInformation (fun r s => e r s / ∑ t, ∑ u, e t u) - log (∑ r, ∑ s, e r s)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ r, ∑ s, e r s := ⟨_, rfl⟩
  rw [← hT] at hE ⊢
  -- the marginals of `p` are `e_r / 2E`, by the symmetry of `e`
  have hrowp : ∀ r, ∑ s, e r s / T = rowSum e r / T := fun r => by
    simp only [div_eq_mul_inv, ← sum_mul]; rfl
  have hcolp : ∀ s, ∑ r, e r s / T = rowSum e s / T := fun s => by
    simp only [div_eq_mul_inv, ← sum_mul]; congr 1; exact sum_congr rfl fun r _ => hsymm r s
  have hterm : ∀ r s, T * (e r s / T * log (e r s / T / (rowSum e r / T * (rowSum e s / T)))) =
      e r s * log (e r s / (rowSum e r * rowSum e s)) + e r s * log T := by
    intro r s
    rcases (he0 r s).eq_or_lt with h | h
    · rw [← h]; simp
    · have hr : 0 < rowSum e r :=
        h.trans_le (single_le_sum (fun s _ => he0 r s) (mem_univ s))
      have hs : 0 < rowSum e s := by
        rw [hsymm] at h
        exact h.trans_le (single_le_sum (fun r _ => he0 s r) (mem_univ r))
      have heq : e r s / T / (rowSum e r / T * (rowSum e s / T)) =
          T * (e r s / (rowSum e r * rowSum e s)) := by
        field_simp
      rw [heq, log_mul hE.ne' (div_pos h (mul_pos hr hs)).ne']
      field_simp
      ring
  unfold mutualInformation
  simp only [hrowp, hcolp]
  rw [mul_sub, mul_sum]
  simp only [mul_sum, hterm, sum_add_distrib, ← sum_mul]
  rw [← hT]
  ring

end Peixoto2012
