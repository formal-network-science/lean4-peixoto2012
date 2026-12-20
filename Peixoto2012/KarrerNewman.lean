module

public import Peixoto2012.SimpleGraphs.Count
public import Peixoto2012.SimpleGraphs.Standard
public import Peixoto2012.Detection.LogLikelihood
public import Karrer2011.StandardSBM
public import Karrer2011.DegreeCorrected

/-! # The comparisons with Karrer and Newman (2011)

Secs. III A, III B and VI compare the paper's expressions with the log-likelihoods of Karrer and
Newman, whose formalization is `Karrer2011/`. For a multigraph `A` on `Fin n` with groups
`g : Fin n → Fin K`, the block counts and the block sizes of the two formalizations agree, and:

* the right-hand side of Eq. (7) is minus Karrer and Newman's maximized log-likelihood of the
  standard blockmodel, up to a term of the multigraph alone (`karrer_ndc`);
* the last term of Eq. (18) is minus half their degree-corrected objective, and minus their
  maximized degree-corrected log-likelihood up to a term of the multigraph alone (`karrer_dc`);
* Eq. (60) with `L = 0` is their degree-corrected objective (`L0_karrer_objectiveDC`). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {n K : ℕ}

/-- The block counts `e_rs` are Karrer and Newman's `m_rs`. -/
theorem blockEdges_eq_karrer (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) :
    blockEdges g A r s = Karrer2011.blockEdges A g r s := rfl

/-- The block sizes `n_r` are Karrer and Newman's group sizes. -/
theorem blockSize_eq_karrer (g : Fin n → Fin K) (r : Fin K) :
    blockSize g r = Karrer2011.groupSize g r := by
  rw [count_blockSize_eq_card, Karrer2011.groupSize]

/-- The block degrees `e_r = ∑_s e_rs` are Karrer and Newman's `κ_r`, by their Eq. (12). -/
theorem partitionBlockDegree_eq_karrer (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r : Fin K) :
    partitionBlockDegree A g r = Karrer2011.groupDegree A g r := by
  rw [partitionBlockDegree, Karrer2011.equation12]
  push_cast
  rfl

/-- The last term of Eq. (7) is compatible with Karrer and Newman's log-likelihood
(`claim:karrer_ndc`, Sec. III A): the right-hand side of Eq. (7), at the block counts of a
multigraph, is minus the maximum of the log-likelihood of their standard blockmodel
(`Karrer2011.equation6`), up to the term `ln ∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!` of the
multigraph alone. -/
theorem karrer_ndc {A : Fin n → Fin n → ℕ} (hA : Karrer2011.IsAdj A) (g : Fin n → Fin K) :
    sparseSimple (blockSize g) (blockEdges g A) =
      -Real.log (Karrer2011.likelihoodNDC A (Karrer2011.omegaHatNDC A g) g) -
        Real.log (Karrer2011.normalizer A) := by
  have h6 := Karrer2011.equation6 hA g
  have hE : undirectedEdges (blockEdges g A) = Karrer2011.numEdges A := by
    have h := Karrer2011.sectionII_totalEdges hA g
    rw [undirectedEdges]
    simp only [blockEdges_eq_karrer]
    have h' : (∑ r, ∑ s, (Karrer2011.blockEdges A g r s : ℝ)) = 2 * Karrer2011.numEdges A := by
      exact_mod_cast h.symm
    rw [h']
    ring
  have hL : edgeLogSum (blockSize g) (blockEdges g A) = Karrer2011.objectiveNDC A g := by
    simp only [edgeLogSum, Karrer2011.objectiveNDC, blockEdges_eq_karrer, blockSize_eq_karrer]
  rw [sparseSimple, hE, hL, h6]
  ring

/-- The last term of Eq. (18) is compatible with Karrer and Newman's log-likelihood of the
degree-corrected blockmodel (`claim:karrer_dc`, Sec. III B): at the block counts of a multigraph,
`(1/2) ∑_rs e_rs ln (e_rs / (e_r e_s))` is half their objective, and their maximized log-likelihood
(`Karrer2011.equation23`) minus `∑_i k_i ln k_i - m - ln ∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!`, a
term of the multigraph alone. -/
theorem karrer_dc {A : Fin n → Fin n → ℕ} (hA : Karrer2011.IsAdj A) (g : Fin n → Fin K) :
    let e : Fin K → Fin K → ℝ := fun r s => (blockEdges g A r s : ℝ)
    (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (rowSum e r * rowSum e s)) =
        Karrer2011.objectiveDC A g / 2 ∧
      (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (rowSum e r * rowSum e s)) =
        Real.log (Karrer2011.likelihoodDC A (Karrer2011.thetaHat A g) (Karrer2011.omegaHatDC A g) g) -
          (∑ i, (Karrer2011.degree A i : ℝ) * Real.log (Karrer2011.degree A i)) +
          Karrer2011.numEdges A + Real.log (Karrer2011.normalizer A) := by
  intro e
  have hrow : ∀ r, rowSum e r = Karrer2011.groupDegree A g r := fun r =>
    partitionBlockDegree_eq_karrer A g r
  have h1 : (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (rowSum e r * rowSum e s)) =
      Karrer2011.objectiveDC A g / 2 := by
    simp only [hrow]
    simp only [Karrer2011.objectiveDC, e, blockEdges_eq_karrer]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Karrer2011.equation23 hA g]
  ring

/-- Eq. (60) with `L = 0` is the objective of Karrer and Newman (`claim:L0_karrer`, Sec. VI):
`L(G | {b_i}) = Karrer2011.objectiveDC A g`, the objective of their Eq. (23). -/
theorem L0_karrer_objectiveDC (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) :
    logLikelihood A g 0 = Karrer2011.objectiveDC A g := by
  rw [L0_karrer]
  simp only [partitionBlockDegree_eq_karrer, Karrer2011.objectiveDC, blockEdges_eq_karrer]

end Peixoto2012
