module

public import Peixoto2012.SimpleGraphs.SoftMaximum
public import Peixoto2012.Multigraphs.SoftMaximum
public import Peixoto2012.HardConstraints.Expansions
public import Peixoto2012.HardConstraints.Heuristic
public import Peixoto2012.Canonical
public import Peixoto2012.Detection.Bias
public import Peixoto2012.Detection.Sampler
public import Peixoto2012.Detection.Greedy
public import Peixoto2012.KarrerNewman

/-! # Peixoto 2012: the proofs of the statements of record

Restates each theorem of `Peixoto2012.Challenge` word for word, in the namespace
`Peixoto2012Challenge`, and proves it from the library. It is the entry point of the library. -/

@[expose] public section

namespace Peixoto2012Challenge

open Peixoto2012 Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

theorem equation2 [LinearOrder β] (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    simpleCount b e =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, ((blockSize b r).choose 2).choose (e r r / 2) :=
  Peixoto2012.equation2 b he

theorem equation8 (b : V → β) (e : β → β → ℕ) :
    digraphCount b e = ∏ r, ∏ s, (blockSize b r * blockSize b s).choose (e r s) :=
  Peixoto2012.equation8 b e

theorem equation8_loopless (b : V → β) (e : β → β → ℕ) :
    looplessDigraphCount b e =
      (∏ r, ∏ s with s ≠ r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, (blockSize b r * (blockSize b r - 1)).choose (e r r) :=
  Peixoto2012.equation8_loopless b e

theorem equation23 [LinearOrder β] (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) :
    multigraphCount b e =
      (∏ r, ∏ s with s < r, Nat.multichoose (blockSize b r * blockSize b s) (e r s)) *
        ∏ r, Nat.multichoose (Nat.multichoose (blockSize b r) 2) (e r r / 2) :=
  Peixoto2012.equation23 b he

theorem equation27 (b : V → β) (e : β → β → ℕ) :
    directedMultigraphCount b e =
      ∏ r, ∏ s, Nat.multichoose (blockSize b r * blockSize b s) (e r s) :=
  Peixoto2012.equation27 b e

theorem equation5 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ r s, r ≠ s → e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, e r r ≤ blockSize b r * (blockSize b r - 1)) :
    compactSimple (blockSize b) e -
          (∑ r, ∑ s, log (1 + blockSize b r * blockSize b s) +
            ∑ r, (e r r : ℝ) * (1 + log (blockSize b r)) / (2 * ((blockSize b r : ℝ) - 1))) ≤
        log (simpleCount b e) ∧
      log (simpleCount b e) ≤ compactSimple (blockSize b) e :=
  Peixoto2012.equation5 b he hoff hdiag

theorem equation24 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    |log (multigraphCount b e) - compactMultigraph (blockSize b) e| ≤
      ∑ r, ∑ s, (1 + 2 * log (1 + blockSize b r * blockSize b s + e r s)) +
        ∑ r, (e r r : ℝ) / (2 * blockSize b r) :=
  Peixoto2012.equation24 b he hne

set_option linter.unusedSectionVars false in
theorem equation39 {S : Type*} [Fintype S] [DecidableEq S] [LinearOrder β] (v : S → V)
    (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s} =
      (∏ r, Nat.multinomial univ (e r)) * (∏ r, ∏ s with r < s, (e r s).factorial) *
        ∏ r, (e r r - 1).doubleFactorial :=
  Peixoto2012.equation39 v b he hrow

variable {K : Type*} [Fintype K] [DecidableEq K]

theorem equation12 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x)
    (hint : ∀ a c, 0 < x a c ∧ x a c < n a * n c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c ∧ y a c ≤ n a * n c) →
      softSimpleEntropy n y ≤ softSimpleEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) + 1) :=
  Peixoto2012.equation12 hn hx hint hmax

set_option linter.unusedSectionVars false in
theorem equation15 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e) :
    SoftConstraints κ n e (classicalLimit κ n e) ∧
      ∀ a c, 0 < e a.1 c.1 → classicalLimit κ n e a c =
        n a * n c * exp (-(log (rowSum e a.1 * rowSum e c.1 / e a.1 c.1) +
          -log (κ a.2) + -log (κ c.2))) :=
  Peixoto2012.equation15 hp

set_option linter.unusedSectionVars false in
theorem equation16 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softSimpleEntropy n (classicalLimit κ n e) = softSimpleClassical κ n e :=
  Peixoto2012.equation16 hp h19

theorem sum_blockEdges_simpleAdj (b : V → β) (G : SimpleGraph V) :
    ∑ r, ∑ s, blockEdges b (simpleAdj G) r s = 2 * Nat.card G.edgeSet :=
  Peixoto2012.sum_blockEdges_simpleAdj b G

theorem card_isPairing (m : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (2 * m)) // IsPairing σ} = (2 * m - 1).doubleFactorial := by
  have h := Peixoto2012.equation38_diag (T := Fin (2 * m)) (by simp)
  simpa using h

end Peixoto2012Challenge
