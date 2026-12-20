module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.GroupTheory.Perm.Basic

/-! # Peixoto 2012: the statements of record

Tiago P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122
(2012), <https://doi.org/10.1103/PhysRevE.85.056122>, arXiv:1112.6028.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Peixoto2012Challenge`. This module imports only Lean and Mathlib.

## Conventions

The vertices form a finite type `V`, the blocks a finite type `β`, and `b : V → β` is the
partition (the paper's `r ∈ [0, B - 1]`). `n_r = blockSize b r`. A graph is given by its matrix
of edge counts `A`, and its block counts are `e_rs = ∑_{i ∈ r} ∑_{j ∈ s} A_ij`. For an undirected
graph `A_ii` is twice the number of self-loops, so that `e_rr` is twice the number of edges inside
block `r`, as in the paper; for a directed graph `A_ij` counts the edges from `i` to `j` and
`e_rr` the edges inside `r`, once. Logarithms are natural, `H = Real.binEntropy` is the binary
entropy in nats, `x / 0 = 0`, `log 0 = 0`, and subtraction in `ℕ` stops at `0`, so that
`(0 - 1)!! = 0!! = 1`, the paper's convention for an empty block.

## The theorems

* `equation2`: the number of simple graphs with block counts `e` is
  `∏_{r > s} C(n_r n_s, e_rs) ∏_r C(C(n_r, 2), e_rr / 2)` (Eqs. (1)-(2)).
* `equation8`: the number of directed graphs with block counts `e`, at most one edge from each
  vertex to each vertex and self-loops allowed, is `∏_rs C(n_r n_s, e_rs)` (Eq. (8) as printed);
  `equation8_loopless`: without self-loops, the diagonal factors are `C(n_r (n_r - 1), e_rr)`. The
  paper's simple graphs have no self-loops, and its `Ω_rr = C(n_r², e_rr)` counts them.
* `equation23`: the number of multigraphs (parallel edges and self-loops) with block counts `e` is
  `∏_{r > s} ((n_r n_s, e_rs)) ∏_r ((((n_r, 2)), e_rr / 2))`, `((N, m)) = C(N + m - 1, m)`
  (Eqs. (22)-(23)); `equation27`: directed multigraphs, `∏_rs ((n_r n_s, e_rs))`.
* `equation5`: Stirling's approximation of the entropy `S_g = ln Ω` of the simple-graph ensemble,
  `S_g ≅ (1/2) ∑_rs n_r n_s H(e_rs / (n_r n_s))`, with explicit error bounds;
  `equation24`: the same for multigraphs, `S_m ≅ (1/2) ∑_rs (n_r n_s + e_rs) H(n_r n_s / (n_r n_s
  + e_rs))`.
* `equation39`: the number of configurations (pairings of half-edges) with block counts `e` is
  `∏_r (e_r! / ∏_s e_rs!) ∏_{r < s} e_rs! ∏_r (e_rr - 1)!!` (Eqs. (37)-(38), and the numerator of
  Eq. (39), which divides it by `∏_i k_i!`).
* The degree-corrected ensemble with soft constraints, on refined blocks `(r, κ)`:
  `equation12`, a maximizer of the entropy (10) under the constraints (13)-(14) solves the system
  (12) for some Lagrange multipliers; `equation15`, the classical limit (15) satisfies the
  constraints exactly and has the Boltzmann form; `equation16`, at the classical limit the
  entropy (10) is Eq. (16).
* Compared theorems: `sum_blockEdges_simpleAdj` (the block counts of a simple graph add up to twice
  its number of edges) and `card_isPairing` (a set of `2m` half-edges has `(2m - 1)!!` pairings). -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Peixoto2012

open Finset

variable {V β : Type*}

/-- `n_r`: the number of vertices in block `r` of the labelling `b`. -/
noncomputable def blockSize (b : V → β) (r : β) : ℕ := Nat.card {i // b i = r}

/-- `e_rs = ∑_{i ∈ r} ∑_{j ∈ s} A i j`: the block counts of the matrix of edge counts `A`. -/
def blockEdges [Fintype V] [DecidableEq β] (b : V → β) (A : V → V → ℕ) (r s : β) : ℕ :=
  ∑ i, ∑ j, if b i = r ∧ b j = s then A i j else 0

/-- The adjacency matrix of a simple graph, with entries in `ℕ`. -/
noncomputable def simpleAdj (G : SimpleGraph V) : V → V → ℕ := by
  classical exact fun i j => if G.Adj i j then 1 else 0

/-- The adjacency matrix of a directed graph (at most one edge from `i` to `j`, self-loops
allowed), with entries in `ℕ`. -/
noncomputable def digraphAdj (G : Digraph V) : V → V → ℕ := by
  classical exact fun i j => if G.Adj i j then 1 else 0

/-- `A` is the matrix of edge counts of an undirected multigraph with self-loops: it is
symmetric, and each diagonal entry is even (a self-loop adds `2`). -/
def IsMultigraph (A : V → V → ℕ) : Prop := (∀ i j, A i j = A j i) ∧ ∀ i, Even (A i i)

/-- Eqs. (1)-(2): `Ω`, the number of simple graphs (no self-loops, no parallel edges) whose block
counts are `e`. -/
noncomputable def simpleCount [Fintype V] [DecidableEq β] (b : V → β) (e : β → β → ℕ) : ℕ :=
  Nat.card {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s}

/-- Eq. (8) as printed: the number of directed graphs with at most one edge from each vertex to
each vertex, self-loops allowed, whose block counts are `e`. -/
noncomputable def digraphCount [Fintype V] [DecidableEq β] (b : V → β) (e : β → β → ℕ) : ℕ :=
  Nat.card {G : Digraph V // ∀ r s, blockEdges b (digraphAdj G) r s = e r s}

/-- The number of directed simple graphs (no self-loops, no parallel edges) whose block counts
are `e`. -/
noncomputable def looplessDigraphCount [Fintype V] [DecidableEq β] (b : V → β)
    (e : β → β → ℕ) : ℕ :=
  Nat.card {G : Digraph V // (∀ i, ¬ G.Adj i i) ∧ ∀ r s, blockEdges b (digraphAdj G) r s = e r s}

/-- Eqs. (22)-(23): `Ω`, the number of undirected multigraphs with self-loops whose block counts
are `e`. -/
noncomputable def multigraphCount [Fintype V] [DecidableEq β] (b : V → β) (e : β → β → ℕ) : ℕ :=
  Nat.card {A : V → V → ℕ // IsMultigraph A ∧ ∀ r s, blockEdges b A r s = e r s}

/-- Eq. (27): the number of directed multigraphs with self-loops whose block counts are `e`. -/
noncomputable def directedMultigraphCount [Fintype V] [DecidableEq β] (b : V → β)
    (e : β → β → ℕ) : ℕ :=
  Nat.card {A : V → V → ℕ // ∀ r s, blockEdges b A r s = e r s}

/-- The block counts of an undirected graph: `e` is symmetric and its diagonal is even. -/
def IsUndirectedBlockMatrix (e : β → β → ℕ) : Prop := (∀ r s, e r s = e s r) ∧ ∀ r, Even (e r r)

/-- Eq. (5): `(1/2) ∑_rs n_r n_s H(e_rs / (n_r n_s))`, with `H` the binary entropy in nats. -/
noncomputable def compactSimple [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  (1 / 2) * ∑ r, ∑ s, (n r * n s : ℝ) * Real.binEntropy (e r s / (n r * n s))

/-- Eq. (24): `(1/2) ∑_rs (n_r n_s + e_rs) H(n_r n_s / (n_r n_s + e_rs))`. -/
noncomputable def compactMultigraph [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  (1 / 2) * ∑ r, ∑ s,
    ((n r * n s : ℝ) + e r s) * Real.binEntropy (n r * n s / ((n r * n s : ℝ) + e r s))

/-- A configuration of the half-edges of a finite set `S` (Sec. V): a pairing of the half-edges,
that is a permutation that is an involution with no fixed point. -/
def IsPairing {S : Type*} (σ : Equiv.Perm S) : Prop := σ * σ = 1 ∧ ∀ s, σ s ≠ s

/-- The number of half-edges `s` of class `x` whose partner `σ s` is of class `y`, for a class map
`c` on the half-edges. With `c` the block of the owner of a half-edge, it is `e_xy`, the diagonal
counting each internal edge twice. -/
def classPairCount {S γ : Type*} [Fintype S] [DecidableEq γ] (c : S → γ) (σ : Equiv.Perm S)
    (x y : γ) : ℕ :=
  #{s | c s = x ∧ c (σ s) = y}

variable {K : Type*} [Fintype β] [Fintype K]

/-- `e_r = ∑_s e_rs` for a real block matrix. -/
noncomputable def rowSum (e : β → β → ℝ) (r : β) : ℝ := ∑ s, e r s

/-- `n_r = ∑_k n (r, k)`. -/
noncomputable def coarseSize (n : β × K → ℝ) (r : β) : ℝ := ∑ k, n (r, k)

/-- `⟨κ^j⟩_r = ∑_k n (r, k) κ_k^j / n_r`, the `j`-th moment of the expected degrees in block
`r`. -/
noncomputable def degreeMoment (κ : K → ℝ) (n : β × K → ℝ) (r : β) (j : ℕ) : ℝ :=
  (∑ k, n (r, k) * κ k ^ j) / coarseSize n r

/-- Eq. (10) as a function of a real matrix `x` on index set `ι`:
`(1/2) ∑_ab n_a n_b H(x_ab / (n_a n_b))`. -/
noncomputable def softSimpleEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ) (x : ι → ι → ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b, n a * n b * Real.binEntropy (x a b / (n a * n b))

/-- The constraints of the ensemble without degree correlations: `x` is symmetric, Eq. (13)
`∑_{κκ'} x_(r,κ),(s,κ') = e_rs` and Eq. (14) `∑_{sκ'} x_(r,κ),(s,κ') = κ n_(r,κ)`. -/
def SoftConstraints (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) (x : β × K → β × K → ℝ) :
    Prop :=
  (∀ a c, x a c = x c a) ∧ (∀ r s, ∑ k, ∑ k', x (r, k) (s, k') = e r s) ∧
    ∀ a, ∑ c, x a c = κ a.2 * n a

/-- Eq. (15), the classical limit: `x_(r,κ),(s,κ') = e_rs n_(r,κ) n_(s,κ') κ κ' / (e_r e_s)`. -/
noncomputable def classicalLimit (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) :
    β × K → β × K → ℝ :=
  fun a c => e a.1 c.1 * n a * n c * κ a.2 * κ c.2 / (rowSum e a.1 * rowSum e c.1)

/-- The right-hand side of Eq. (16):
`E - ∑_κ N_κ κ ln κ - (1/2) ∑_rs e_rs ln (e_rs/(e_r e_s))
 - (1/2) ∑_rs n_r n_s ∑_{l ≥ 1} (e_rs/(e_r e_s))^{l+1} ⟨κ^{l+1}⟩_r ⟨κ^{l+1}⟩_s / (l (l+1))`,
with `E = ∑_rs e_rs / 2` and `N_κ = ∑_r n_(r,κ)`. -/
noncomputable def softSimpleClassical (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * Real.log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (rowSum e r * rowSum e s)) -
    (1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))

/-- The standing assumptions on the parameters of the soft ensemble: nonnegative sizes of the
refined blocks (an expected degree may be absent from a block), positive expected degrees, a
symmetric nonnegative block matrix with positive row sums, and the consistency
`∑_κ κ n_(r,κ) = e_r` (the label `(r, κ)` is meaningful). -/
structure SoftParams (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) : Prop where
  size_nonneg : ∀ a, 0 ≤ n a
  degree_pos : ∀ k, 0 < κ k
  symm : ∀ r s, e r s = e s r
  nonneg : ∀ r s, 0 ≤ e r s
  rowSum_pos : ∀ r, 0 < rowSum e r
  consistent : ∀ r, ∑ k, κ k * n (r, k) = rowSum e r

end Peixoto2012
-- END SHARED DEFINITIONS

namespace Peixoto2012Challenge

open Peixoto2012 Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eqs. (1)-(2)**: the number of simple graphs with block counts `e`. -/
theorem equation2 [LinearOrder β] (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    simpleCount b e =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, ((blockSize b r).choose 2).choose (e r r / 2) := by
  sorry

/-- **Eq. (8)** as printed: directed graphs, self-loops allowed. -/
theorem equation8 (b : V → β) (e : β → β → ℕ) :
    digraphCount b e = ∏ r, ∏ s, (blockSize b r * blockSize b s).choose (e r s) := by
  sorry

/-- **Eq. (8)** for loopless directed graphs. -/
theorem equation8_loopless (b : V → β) (e : β → β → ℕ) :
    looplessDigraphCount b e =
      (∏ r, ∏ s with s ≠ r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, (blockSize b r * (blockSize b r - 1)).choose (e r r) := by
  sorry

/-- **Eqs. (22)-(23)**: the number of multigraphs with block counts `e`. -/
theorem equation23 [LinearOrder β] (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) :
    multigraphCount b e =
      (∏ r, ∏ s with s < r, Nat.multichoose (blockSize b r * blockSize b s) (e r s)) *
        ∏ r, Nat.multichoose (Nat.multichoose (blockSize b r) 2) (e r r / 2) := by
  sorry

/-- **Eq. (27)**: the number of directed multigraphs with block counts `e`. -/
theorem equation27 (b : V → β) (e : β → β → ℕ) :
    directedMultigraphCount b e =
      ∏ r, ∏ s, Nat.multichoose (blockSize b r * blockSize b s) (e r s) := by
  sorry

/-- **Eq. (5)**: `(5) - ∑_rs ln (1 + n_r n_s) - ∑_r e_rr (1 + ln n_r) / (2 (n_r - 1)) ≤ S_g ≤ (5)`,
for the parameters of a nonempty ensemble. -/
theorem equation5 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ r s, r ≠ s → e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, e r r ≤ blockSize b r * (blockSize b r - 1)) :
    compactSimple (blockSize b) e -
          (∑ r, ∑ s, log (1 + blockSize b r * blockSize b s) +
            ∑ r, (e r r : ℝ) * (1 + log (blockSize b r)) / (2 * ((blockSize b r : ℝ) - 1))) ≤
        log (simpleCount b e) ∧
      log (simpleCount b e) ≤ compactSimple (blockSize b) e := by
  sorry

/-- **Eq. (24)**: `|S_m - (24)| ≤ ∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr / (2 n_r)`, for
the parameters of a nonempty ensemble. -/
theorem equation24 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    |log (multigraphCount b e) - compactMultigraph (blockSize b) e| ≤
      ∑ r, ∑ s, (1 + 2 * log (1 + blockSize b r * blockSize b s + e r s)) +
        ∑ r, (e r r : ℝ) / (2 * blockSize b r) := by
  sorry

/-- **Eqs. (37)-(39)**: the number of configurations of the half-edges `S` (owned by the vertices
through `v`) with block counts `e`. -/
theorem equation39 {S : Type*} [Fintype S] [DecidableEq S] [LinearOrder β] (v : S → V)
    (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s} =
      (∏ r, Nat.multinomial univ (e r)) * (∏ r, ∏ s with r < s, (e r s).factorial) *
        ∏ r, (e r r - 1).doubleFactorial := by
  sorry

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **Eqs. (12)-(14)**: a maximizer of the entropy (10) under the constraints (13)-(14), with every
entry strictly between `0` and `n_a n_c`, solves the system (12) for some multipliers. -/
theorem equation12 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x)
    (hint : ∀ a c, 0 < x a c ∧ x a c < n a * n c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c ∧ y a c ≤ n a * n c) →
      softSimpleEntropy n y ≤ softSimpleEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) + 1) := by
  sorry

/-- **Eq. (15)**: the classical limit satisfies the constraints (13)-(14) and has the Boltzmann
form `n_a n_c exp (-(λ_rs + μ_a + μ_c))`, `λ_rs = ln (e_r e_s / e_rs)`, `μ_(r,κ) = -ln κ`. -/
theorem equation15 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e) :
    SoftConstraints κ n e (classicalLimit κ n e) ∧
      ∀ a c, 0 < e a.1 c.1 → classicalLimit κ n e a c =
        n a * n c * exp (-(log (rowSum e a.1 * rowSum e c.1 / e a.1 c.1) +
          -log (κ a.2) + -log (κ c.2))) := by
  sorry

/-- **Eq. (16)**: at the classical limit, the entropy (10) equals the right-hand side of (16),
when every argument of `H` (for expected degrees present in the blocks) is at most `1`. -/
theorem equation16 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softSimpleEntropy n (classicalLimit κ n e) = softSimpleClassical κ n e := by
  sorry

/-- Compared theorem: the block counts of a simple graph add up to twice its number of edges. -/
theorem sum_blockEdges_simpleAdj (b : V → β) (G : SimpleGraph V) :
    ∑ r, ∑ s, blockEdges b (simpleAdj G) r s = 2 * Nat.card G.edgeSet := by
  sorry

/-- Compared theorem: a set of `2m` half-edges has `(2m - 1)!!` pairings. -/
theorem card_isPairing (m : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (2 * m)) // IsPairing σ} = (2 * m - 1).doubleFactorial := by
  sorry

end Peixoto2012Challenge
