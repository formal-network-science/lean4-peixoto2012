module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import NetworkScience.ForMathlib.Combinatorics.Pairing

/-! # King (2004): the configurations that make a multigraph

O. D. King, *Comment on "Subgraphs in random networks"*, Physical Review E 70, 058101 (2004).

In the configuration model the half-edges ("stubs") of the vertices are paired uniformly at
random. A simple graph with degrees `k_i` comes from `∏_i k_i!` pairings, but a multigraph comes
from fewer: a vertex pair joined by `w_ij` parallel edges divides the number by `w_ij!`, and a
vertex with `w_ii` self-loops by `w_ii! 2^{w_ii}`, so that multigraphs are not equally likely.

Here the half-edges form a finite type `S`, the half-edge `s` belongs to the vertex `v s`, a
pairing is an involution of `S` with no fixed point, and `w i j` (for `i ≠ j`) is the number of
edges between `i` and `j`, `w i i` the number of self-loops at `i`. -/

@[expose] public section

namespace External.King2004

open Finset

variable {S V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A pairing of the half-edges: an involution with no fixed point. -/
def IsPairing (σ : Equiv.Perm S) : Prop := σ * σ = 1 ∧ ∀ s, σ s ≠ s

/-- The pairing `σ` makes the multigraph with `w i j` edges between `i ≠ j` and `w i i`
self-loops at `i`: `w i j` half-edges of `i` are paired with half-edges of `j`, and `2 w i i` with
half-edges of `i`. -/
def Makes (v : S → V) (σ : Equiv.Perm S) (w : V → V → ℕ) : Prop :=
  (∀ i j, i ≠ j → #{s | v s = i ∧ v (σ s) = j} = w i j) ∧
    ∀ i, #{s | v s = i ∧ v (σ s) = i} = 2 * w i i

/-- The number of pairings that make a multigraph `w` whose degrees are those of the half-edges is
`∏_i k_i! / (∏_{i < j} w_ij! ∏_i w_ii! 2^{w_ii})`.

Proof: from the count of pairings by class pairs (`Equiv.Perm.card_isPairing_classPairCount_mul`),
with the vertices as classes: `σ` makes `w` when its class-pair counts are `M_ij = w_ij` for
`i ≠ j` and `M_ii = 2 w_ii`, and `M_ii!! = (2 w_ii)!! = 2^{w_ii} w_ii!`. -/
theorem card_pairings_makes [LinearOrder V] (v : S → V) (w : V → V → ℕ)
    (hsymm : ∀ i j, w i j = w j i)
    (hdeg : ∀ i, (∑ j with j ≠ i, w i j) + 2 * w i i = #{s | v s = i}) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ Makes v σ w} *
        (∏ i, ∏ j with i < j, (w i j).factorial) * ∏ i, ((w i i).factorial * 2 ^ w i i) =
      ∏ i, (#{s | v s = i}).factorial := by
  obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  set M : V → V → ℕ := fun i j => if i = j then 2 * w i i else w i j with hM
  have hMsymm : ∀ i j, M i j = M j i := by
    intro i j
    by_cases h : i = j
    · subst h
      rfl
    · simp only [hM, h, Ne.symm h, ite_false]
      exact hsymm i j
  have hMeven : ∀ i, Even (M i i) := fun i => by simp [hM]
  have hMrow : ∀ i, ∑ j, M i j = #{s | v s = i} := by
    intro i
    rw [← hdeg i, ← sum_filter_add_sum_filter_not univ (fun j => j ≠ i)]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      simp [hM, Ne.symm hj]
    · rw [sum_congr (s₂ := {i}) (by ext j; simp) fun _ _ => rfl, sum_singleton]
      simp [hM]
  have hiff : ∀ σ : Equiv.Perm S, (IsPairing σ ∧ Makes v σ w) ↔
      (Equiv.Perm.IsPairing σ ∧ Equiv.Perm.classPairCount v σ = M) := by
    intro σ
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ⟨fun i j hij => ?_, fun i => ?_⟩⟩
    · funext i j
      by_cases hij : i = j
      · subst hij
        simp [hM, Equiv.Perm.classPairCount, h.2 i]
      · simp [hM, hij, Equiv.Perm.classPairCount, h.1 i j hij]
    · simpa [hM, hij, Equiv.Perm.classPairCount] using congrFun (congrFun h i) j
    · simpa [hM, Equiv.Perm.classPairCount] using congrFun (congrFun h i) i
  have hoff : ∏ i, ∏ j with i < j, (w i j).factorial = ∏ i, ∏ j with i < j, (M i j).factorial :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj
      simp [hM, hj.ne]
  have hdiag : ∏ i, ((w i i).factorial * 2 ^ w i i) = ∏ i, (M i i).doubleFactorial :=
    prod_congr rfl fun i _ => by
      simp only [hM, ↓reduceIte, Nat.doubleFactorial_two_mul]
      exact mul_comm _ _
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), hoff, hdiag]
  exact Equiv.Perm.card_isPairing_classPairCount_mul v hMsymm hMeven hMrow

end External.King2004
