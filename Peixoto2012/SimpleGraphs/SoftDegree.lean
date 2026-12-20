module

public import Peixoto2012.SimpleGraphs.Standard
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.PSeries
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Sec. III B: simple graphs, degree-corrected ensembles with "soft" constraints

The vertices are sorted into refined blocks `(r, k)`: `r` is the block and `k` the label of the
expected degree `κ k`. The ensemble is the standard one on the refined blocks, so its entropy is
Eq. (5) on them, Eq. (10). The rest of the section treats the entropy (10) as a function of a real
matrix `x` on the refined blocks:

* maximizing it under the constraints (13)-(14) gives the system (12) (Lagrange multipliers);
* the classical limit (15) solves the constraints exactly, and it is the solution of the
  constraints of the Boltzmann form that (12) takes when `exp (λ + μ + μ') ≫ 1`;
* at (15), the entropy (10) is Eq. (16), exactly;
* under the sparsity condition (17), (16) is (18) up to `ε E`;
* the series in (16) converges exactly under (19).

The refined blocks are the type `β × K`; `n (r, k)` is the number of vertices of block `r` with
expected degree `κ k`, `n_r = ∑_k n (r, k)` and `⟨κ^j⟩_r = ∑_k n (r, k) κ_k^j / n_r`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- The right-hand side of Eq. (18):
`E - ∑_κ N_κ κ ln κ - (1/2) ∑_rs e_rs ln (e_rs/(e_r e_s))`. -/
noncomputable def softSimpleSparse (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s))

/-- **Eq. (10)** (`eq:ssd`): the soft degree-corrected ensemble is the standard ensemble on the
refined blocks `(r, κ)`, so Eq. (5) holds for it with the refined sizes and block counts. -/
theorem equation10 {V : Type*} [Fintype V] [DecidableEq V]
    (b : V → β) (d : V → K) {e : β × K → β × K → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ a c, a ≠ c → e a c ≤ blockSize (fun i => (b i, d i)) a *
      blockSize (fun i => (b i, d i)) c)
    (hdiag : ∀ a, e a a ≤ blockSize (fun i => (b i, d i)) a *
      (blockSize (fun i => (b i, d i)) a - 1)) :
    compactSimple (blockSize (fun i => (b i, d i))) e -
        stirlingErrorSimple (blockSize (fun i => (b i, d i))) e ≤
      log (simpleCount (fun i => (b i, d i)) e) ∧
    log (simpleCount (fun i => (b i, d i)) e) ≤ compactSimple (blockSize (fun i => (b i, d i))) e :=
  equation5 _ he hoff hdiag

/-- Eq. (10) as a function of a real matrix agrees with Eq. (5) at natural block counts. -/
theorem softSimpleEntropy_cast {ι : Type*} [Fintype ι] (n : ι → ℕ) (e : ι → ι → ℕ) :
    softSimpleEntropy (fun a => (n a : ℝ)) (fun a c => (e a c : ℝ)) = compactSimple n e :=
  rfl

/-- Relabelling the vertices by a permutation `σ`: the adjacency matrix of the graph pulled back
along `σ` is that of the original graph at `(σ x, σ y)`. -/
private theorem simpleAdj_comap {V : Type*} (σ : V ≃ V) (G : SimpleGraph V) (x y : V) :
    simpleAdj (G.comap σ) x y = simpleAdj G (σ x) (σ y) := by
  unfold simpleAdj
  split_ifs with h1 h2 h2 <;> simp_all [SimpleGraph.comap_adj]

/-- A permutation of the vertices that preserves the labelling preserves the block counts. -/
private theorem blockEdges_comap {V : Type*} [Fintype V] {γ : Type*} [DecidableEq γ] (b : V → γ)
    (σ : V ≃ V) (hσ : ∀ x, b (σ x) = b x) (G : SimpleGraph V) (r s : γ) :
    blockEdges b (simpleAdj (G.comap σ)) r s = blockEdges b (simpleAdj G) r s := by
  unfold blockEdges
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  rw [simpleAdj_comap, hσ, hσ]

/-- The average degree of the vertices of a refined block `(r, κ)` is exactly `κ`
(`claim:refined_mean_degree`, Sec. III B): in every graph of the refined ensemble, the degrees of
the vertices of a block add up to `e_(r,κ) = ∑_{sκ'} e_(r,κ),(s,κ')`, which the label requires to
be `κ n_(r,κ)`. -/
theorem refined_mean_degree {V : Type*} [Fintype V] [DecidableEq V] {γ : Type*} [Fintype γ]
    [DecidableEq γ] (b : V → γ) (G : SimpleGraph V) (a : γ) :
    ∑ i with b i = a, ∑ j, simpleAdj G i j = ∑ c, blockEdges b (simpleAdj G) a c := by
  simp only [blockEdges]
  rw [Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [h]
  · simp [h]

/-- Each expected degree `κ_i` is the mean of the degree of `i` over the ensemble
(`claim:soft_expected_degree`, Sec. III B): over the simple graphs with refined block counts `e`,
the degree of a vertex of block `a` averages `e_a / n_a`. -/
theorem soft_expected_degree {V : Type*} [Fintype V] [DecidableEq V] {γ : Type*} [Fintype γ]
    [DecidableEq γ] (b : V → γ) (e : γ → γ → ℕ) (i : V) :
    (∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
        (∑ j, simpleAdj G.1 i j : ℝ)) =
      ((∑ c, (e (b i) c : ℝ)) / blockSize b (b i)) * simpleCount b e := by
  -- the swap of two vertices of the same block maps the ensemble onto itself
  have hswap : ∀ j, b j = b i →
      (∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
        (∑ k, simpleAdj G.1 j k : ℝ)) =
      ∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
        (∑ k, simpleAdj G.1 i k : ℝ) := by
    intro j hj
    have hσ : ∀ x, b (Equiv.swap i j x) = b x := by
      intro x
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hj]
      · rw [h2, hj]
      · rfl
    let φ : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s} →
        {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s} :=
      fun G => ⟨G.1.comap (Equiv.swap i j), fun r s => by
        rw [blockEdges_comap b _ hσ]; exact G.2 r s⟩
    have hφ : Function.Involutive φ := by
      intro G
      apply Subtype.ext
      ext x y
      simp [φ, Equiv.swap_apply_self]
    refine Fintype.sum_bijective φ hφ.bijective _ _ fun G => ?_
    simp only [φ, simpleAdj_comap, Equiv.swap_apply_left]
    exact (Equiv.sum_comp (Equiv.swap i j) (fun k => (simpleAdj G.1 j k : ℝ))).symm
  have hblock : (blockSize b (b i) : ℝ) = (univ.filter fun j => b j = b i).card := by
    rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : (0 : ℝ) < blockSize b (b i) := by
    rw [hblock]; exact_mod_cast Finset.card_pos.2 ⟨i, by simp⟩
  have hcount : (simpleCount b e : ℝ) =
      Fintype.card {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s} := by
    rw [simpleCount, Nat.card_eq_fintype_card]
  -- the degrees of the vertices of the block add up to `e_(b i)` in every graph
  have key : (blockSize b (b i) : ℝ) *
      ∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
        (∑ j, simpleAdj G.1 i j : ℝ) = (∑ c, (e (b i) c : ℝ)) * simpleCount b e := by
    calc (blockSize b (b i) : ℝ) *
          ∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
            (∑ j, simpleAdj G.1 i j : ℝ)
        = ∑ j ∈ univ.filter (fun j => b j = b i),
            ∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
              (∑ k, simpleAdj G.1 i k : ℝ) := by
          rw [hblock, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ univ.filter (fun j => b j = b i),
            ∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
              (∑ k, simpleAdj G.1 j k : ℝ) :=
          Finset.sum_congr rfl fun j hj => (hswap j (Finset.mem_filter.1 hj).2).symm
      _ = ∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
            ∑ j ∈ univ.filter (fun j => b j = b i), (∑ k, simpleAdj G.1 j k : ℝ) :=
          Finset.sum_comm
      _ = ∑ _G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
            (∑ c, (e (b i) c : ℝ)) := by
          refine Finset.sum_congr rfl fun G _ => ?_
          have h1 := refined_mean_degree b G.1 (b i)
          rw [Finset.sum_congr rfl fun c _ => G.2 (b i) c] at h1
          exact_mod_cast h1
      _ = (∑ c, (e (b i) c : ℝ)) * simpleCount b e := by
          rw [Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul, mul_comm]
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm]
  exact key

omit [DecidableEq β] [DecidableEq K] in
/-- An expected degree is at most the number of vertices (`claim:powerlaw_inconsistent`,
Sec. III B): under the constraint (14) with `0 ≤ x ≤ n n'`, `κ ≤ N`; a distribution of expected
degrees with diverging moments is incompatible with a simple-graph ensemble. -/
theorem kappa_le_size {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hx : SoftConstraints κ n e x) (hbox : ∀ a c, 0 ≤ x a c ∧ x a c ≤ n a * n c) {a : β × K}
    (ha : 0 < n a) : κ a.2 ≤ ∑ c, n c := by
  have hle : ∑ c, x a c ≤ ∑ c, n a * n c := Finset.sum_le_sum fun c _ => (hbox a c).2
  rw [hx.2.2 a, ← Finset.mul_sum, mul_comm (n a)] at hle
  exact le_of_mul_le_mul_right hle ha

/-- The classical limit of the Fermi factor (Sec. III B):
`|1 / (exp t + 1) - exp (-t)| ≤ exp (-2t)`, so `1/(exp t + 1) ≅ exp (-t)` when `exp t ≫ 1`. -/
theorem fermi_classical (t : ℝ) :
    |1 / (exp t + 1) - exp (-t)| ≤ exp (-2 * t) := by
  have h1 : 0 < exp t := exp_pos t
  have key : 1 / (exp t + 1) - exp (-t) = -(exp (-t) / (exp t + 1)) := by
    rw [exp_neg]; field_simp; ring
  rw [key, abs_neg, abs_of_pos (by positivity)]
  have h2 : exp (-2 * t) = exp (-t) / exp t := by rw [← exp_sub]; ring_nf
  rw [h2]
  exact div_le_div_of_nonneg_left (exp_pos _).le h1 (by linarith)

omit [DecidableEq β] [DecidableEq K] in
/-- The constraint on the rows fixes the multipliers of the refined blocks up to a factor of the
block: if `x_ac = n_a n_c L_rs E_a G_c` and `∑_c x_ac = p_κ n_a` with `p > 0`, then
`n_a E_a = n_a p_κ u_r` for some `u` (`u_r = 1 / ∑_c n_c L_rc G_c`). -/
private theorem soft_boltzmann_row {n : β × K → ℝ} {p : K → ℝ} (hp : ∀ k, 0 < p k)
    {x : β × K → β × K → ℝ} {L : β → β → ℝ} {E G : β × K → ℝ}
    (hx : ∀ a c, x a c = n a * n c * L a.1 c.1 * E a * G c)
    (hrow : ∀ a, ∑ c, x a c = p a.2 * n a) :
    ∃ u : β → ℝ, ∀ a, n a * E a = n a * p a.2 * u a.1 := by
  refine ⟨fun r => (∑ c, n c * L r c.1 * G c)⁻¹, fun a => ?_⟩
  rcases eq_or_ne (n a) 0 with h | h
  · simp [h]
  · have h1 : n a * (E a * ∑ c, n c * L a.1 c.1 * G c) = n a * p a.2 := by
      rw [mul_comm (n a) (p a.2), ← hrow a, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hx]
      ring
    have h2 : E a * ∑ c, n c * L a.1 c.1 * G c = p a.2 := mul_left_cancel₀ h h1
    have hD : ∑ c, n c * L a.1 c.1 * G c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      exact (hp a.2).ne' h2.symm
    rw [← h2, mul_assoc, mul_inv_cancel_right₀ hD]

omit [Fintype β] [DecidableEq β] [DecidableEq K] in
/-- The constraint (13) fixes the multipliers of the block pairs: if
`x_ac = n_a n_c L_rs E_a G_c` with `n_a E_a = n_a p_κ u_r` and `n_c G_c = n_c q_κ' v_s`, and
`∑_κ p_κ n_(r,κ) = R_r ≠ 0`, `∑_κ q_κ n_(s,κ) = C_s ≠ 0`, then (13) gives
`L_rs u_r v_s = e_rs / (R_r C_s)`, so `x_ac = e_rs n_a n_c p_κ q_κ' / (R_r C_s)`. -/
private theorem soft_boltzmann_block {n : β × K → ℝ} {e : β → β → ℝ} {p q : K → ℝ}
    {R C : β → ℝ} (hR : ∀ r, R r ≠ 0) (hC : ∀ s, C s ≠ 0)
    (hpR : ∀ r, ∑ k, p k * n (r, k) = R r) (hqC : ∀ s, ∑ k, q k * n (s, k) = C s)
    {x : β × K → β × K → ℝ} {L : β → β → ℝ} {E G : β × K → ℝ} {u v : β → ℝ}
    (hx : ∀ a c, x a c = n a * n c * L a.1 c.1 * E a * G c)
    (hE : ∀ a, n a * E a = n a * p a.2 * u a.1) (hG : ∀ c, n c * G c = n c * q c.2 * v c.1)
    (h13 : ∀ r s, ∑ k, ∑ k', x (r, k) (s, k') = e r s) (a c : β × K) :
    x a c = e a.1 c.1 * n a * n c * p a.2 * q c.2 / (R a.1 * C c.1) := by
  have hx' : ∀ a c, x a c = L a.1 c.1 * u a.1 * v c.1 * ((p a.2 * n a) * (q c.2 * n c)) := by
    intro a c
    rw [hx, show n a * n c * L a.1 c.1 * E a * G c = L a.1 c.1 * (n a * E a) * (n c * G c) by ring,
      hE, hG]
    ring
  have hL : ∀ r s, L r s * u r * v s = e r s / (R r * C s) := by
    intro r s
    rw [eq_div_iff (mul_ne_zero (hR r) (hC s)), ← h13 r s, ← hpR r, ← hqC s, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [hx']
  rw [hx', hL]
  ring

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (15)** (`eq:classical_limit`): the classical limit satisfies the constraints (13) and
(14) exactly, and it is of the Boltzmann form `n_a n_c exp (-(λ_rs + μ_a + μ_c))` that Eq. (12)
takes when `exp (λ + μ + μ') ≫ 1`, with `λ_rs = ln (e_r e_s / e_rs)` and `μ_(r,κ) = -ln κ`. -/
theorem equation15 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e) :
    SoftConstraints κ n e (classicalLimit κ n e) ∧
      ∀ a c, 0 < e a.1 c.1 → classicalLimit κ n e a c =
        n a * n c * exp (-(log (rowSum e a.1 * rowSum e c.1 / e a.1 c.1) +
          -log (κ a.2) + -log (κ c.2))) := by
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  refine ⟨⟨fun a c => ?_, fun r s => ?_, fun a => ?_⟩, fun a c hac => ?_⟩
  · simp only [classicalLimit]; rw [hp.symm a.1 c.1]; ring
  · calc ∑ k, ∑ k', classicalLimit κ n e (r, k) (s, k')
        = e r s / (rowSum e r * rowSum e s) *
            ((∑ k, κ k * n (r, k)) * (∑ k', κ k' * n (s, k'))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [classicalLimit]; ring
      _ = e r s := by
          rw [hp.consistent, hp.consistent]
          field_simp [(hR r).ne', (hR s).ne']
  · calc ∑ c, classicalLimit κ n e a c = ∑ s, ∑ k', classicalLimit κ n e a (s, k') :=
          Fintype.sum_prod_type _
      _ = ∑ s, κ a.2 * n a / rowSum e a.1 * e a.1 s / rowSum e s *
            ∑ k', κ k' * n (s, k') := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [classicalLimit]; ring
      _ = ∑ s, κ a.2 * n a / rowSum e a.1 * e a.1 s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hp.consistent]
          field_simp [(hR s).ne']
      _ = κ a.2 * n a := by
          rw [← Finset.mul_sum]
          change κ a.2 * n a / rowSum e a.1 * rowSum e a.1 = κ a.2 * n a
          field_simp [(hR a.1).ne']
  · have h1 : 0 < rowSum e a.1 * rowSum e c.1 / e a.1 c.1 :=
      div_pos (mul_pos (hR _) (hR _)) hac
    rw [show -(log (rowSum e a.1 * rowSum e c.1 / e a.1 c.1) + -log (κ a.2) + -log (κ c.2)) =
        -log (rowSum e a.1 * rowSum e c.1 / e a.1 c.1) + log (κ a.2) + log (κ c.2) by ring,
      exp_add, exp_add, exp_neg, exp_log h1, exp_log (hp.degree_pos _),
      exp_log (hp.degree_pos _)]
    simp only [classicalLimit]
    field_simp [(hR a.1).ne', (hR c.1).ne', hac.ne']

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (15)** (`eq:classical_limit`), its derivation: a solution of the constraints (13) and
(14) of the Boltzmann form `x_ac = n_a n_c exp (-(λ_rs + μ_a + μ_c))`, which Eq. (12) takes when
`exp (λ + μ + μ') ≫ 1`, is the classical limit (15). By (14), `exp (-μ_(r,κ)) = κ c_r` for the
labels present (`n_(r,κ) > 0`), with `c_r` depending only on the block `r`; by (13),
`exp (-λ_rs) c_r c_s = e_rs / (e_r e_s)`; hence `x_ac = e_rs n_a n_c κ κ' / (e_r e_s)`. An absent
label has `x = 0`, as in (15). -/
theorem equation15_derivation {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ}
    (hp : SoftParams κ n e) {x : β × K → β × K → ℝ} (hx : SoftConstraints κ n e x)
    {lam : β → β → ℝ} {mu : β × K → ℝ}
    (hB : ∀ a c, x a c = n a * n c * exp (-(lam a.1 c.1 + mu a + mu c))) :
    ∀ a c, x a c = classicalLimit κ n e a c := by
  obtain ⟨-, h13, h14⟩ := hx
  have hx' : ∀ a c, x a c = n a * n c * exp (-lam a.1 c.1) * exp (-mu a) * exp (-mu c) := by
    intro a c
    rw [hB, show -(lam a.1 c.1 + mu a + mu c) = -lam a.1 c.1 + -mu a + -mu c by ring, exp_add,
      exp_add]
    ring
  -- (14): `n_a exp (-μ_a) = n_a κ c_r`
  obtain ⟨u, hu⟩ := soft_boltzmann_row (L := fun r s => exp (-lam r s))
    (E := fun a => exp (-mu a)) (G := fun a => exp (-mu a)) hp.degree_pos hx' h14
  -- (13): `exp (-λ_rs) c_r c_s = e_rs / (e_r e_s)`
  exact soft_boltzmann_block (fun r => (hp.rowSum_pos r).ne') (fun r => (hp.rowSum_pos r).ne')
    hp.consistent hp.consistent (L := fun r s => exp (-lam r s)) (E := fun a => exp (-mu a))
    (G := fun a => exp (-mu a)) hx' hu hu h13

omit [Fintype β] [DecidableEq β] [DecidableEq K] in
/-- `n_r > 0` for a block with `∑_κ p_κ n_(r,κ) > 0`, the refined sizes being nonnegative. -/
theorem soft_coarseSize_pos {p : K → ℝ} {n : β × K → ℝ} (hn : ∀ a, 0 ≤ n a) {r : β}
    (h : 0 < ∑ k, p k * n (r, k)) : 0 < coarseSize n r := by
  by_contra h'
  have h0 : ∀ k ∈ (univ : Finset K), n (r, k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hn (r, k)).1
      (le_antisymm (not_lt.1 h') (Finset.sum_nonneg fun k _ => hn (r, k)))
  rw [Finset.sum_eq_zero fun k hk => by rw [h0 k hk, mul_zero]] at h
  exact lt_irrefl _ h

omit [DecidableEq β] [DecidableEq K] in
/-- A double sum over the refined blocks, as a sum over the blocks and the degree labels. -/
theorem soft_sum_prod {M : Type*} [AddCommMonoid M] (f : β × K → β × K → M) :
    ∑ a, ∑ b, f a b = ∑ r, ∑ s, ∑ k, ∑ k', f (r, k) (s, k') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq β] [DecidableEq K] in
/-- Summing a function of the blocks against `x`, under the constraint (13). -/
theorem soft_sum_block (X : β × K → β × K → ℝ) (e g : β → β → ℝ)
    (h13 : ∀ r s, ∑ k, ∑ k', X (r, k) (s, k') = e r s) :
    ∑ a, ∑ b, X a b * g a.1 b.1 = ∑ r, ∑ s, e r s * g r s := by
  rw [soft_sum_prod]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← h13, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

omit [DecidableEq β] [DecidableEq K] in
/-- Summing `ln p` of the degree label of the first end against `x`, under the constraint (14)
on the rows: `∑_ab x_ab ln p_a = ∑_κ N_κ p_κ ln p_κ`. -/
theorem soft_sum_log_row (n : β × K → ℝ) (p : K → ℝ) (X : β × K → β × K → ℝ)
    (hrow : ∀ a, ∑ b, X a b = p a.2 * n a) :
    ∑ a, ∑ b, X a b * log (p a.2) = ∑ k, (∑ r, n (r, k)) * p k * log (p k) := by
  simp only [← Finset.sum_mul, hrow]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

omit [DecidableEq β] [DecidableEq K] in
/-- Summing `ln q` of the degree label of the second end against `x`, under the constraint on
the columns: `∑_ab x_ab ln q_b = ∑_κ N_κ q_κ ln q_κ`. -/
theorem soft_sum_log_col (n : β × K → ℝ) (q : K → ℝ) (X : β × K → β × K → ℝ)
    (hcol : ∀ b, ∑ a, X a b = q b.2 * n b) :
    ∑ a, ∑ b, X a b * log (q b.2) = ∑ k, (∑ r, n (r, k)) * q k * log (q k) := by
  rw [Finset.sum_comm]
  exact soft_sum_log_row n q (fun b a => X a b) hcol

/-- One term of Eq. (10) at the classical limit, by the series form (4) of a term of Eq. (6)
(`ent_mul_binEntropy_div_eq_series`): with `y = c p q ≤ 1` and `x = N y`,
`N H(x / N) = x - x ln c - x ln p - x ln q - N ∑_{l ≥ 1} y^{l+1} / (l (l+1))`. -/
theorem soft_term_simple {N c p q : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q)
    (h1 : 0 < N → c * p * q ≤ 1) :
    N * binEntropy (N * (c * p * q) / N) =
      N * (c * p * q) - N * (c * p * q) * log c - N * (c * p * q) * log p -
        N * (c * p * q) * log q - N * ∑' l : ℕ, (c * p * q) ^ (l + 2) / ((l + 1) * (l + 2)) := by
  rcases hN.lt_or_eq with hN | rfl
  · have hy : 0 ≤ c * p * q := by positivity
    rw [ent_mul_binEntropy_div_eq_series (by positivity) (by nlinarith [h1 hN]),
      mul_div_cancel_left₀ _ hN.ne']
    rcases hc.lt_or_eq with hc | rfl
    · rw [log_mul (by positivity) hq.ne', log_mul hc.ne' hp.ne']; ring
    · simp
  · simp

omit [DecidableEq K] in
/-- The exchange of the sums over the degree labels and over `l`: for weights `f, g ≥ 0` and
`c p_κ q_κ' ≤ 1` on the labels of positive weight,
`∑_{κκ'} f_κ g_κ' ∑_l w_l (c p_κ q_κ')^{l+2} / ((l+1)(l+2))
 = ∑_l w_l c^{l+2} (∑_κ f_κ p_κ^{l+2}) (∑_κ' g_κ' q_κ'^{l+2}) / ((l+1)(l+2))`, the series on the
right converging. -/
theorem soft_hasSum_pair (w : ℕ → ℝ)
    (hw : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Summable fun l : ℕ => w l * y ^ (l + 2) / ((l + 1) * (l + 2)))
    {f g p q : K → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hp : ∀ k, 0 < p k)
    (hq : ∀ k, 0 < q k) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ k k', 0 < f k → 0 < g k' → c * p k * q k' ≤ 1) :
    HasSum (fun l : ℕ => w l * c ^ (l + 2) * (∑ k, f k * p k ^ (l + 2)) *
        (∑ k, g k * q k ^ (l + 2)) / ((l + 1) * (l + 2)))
      (∑ k, ∑ k', f k * g k' *
        ∑' l : ℕ, w l * (c * p k * q k') ^ (l + 2) / ((l + 1) * (l + 2))) := by
  have hterm : ∀ k k', HasSum (fun l : ℕ => f k * g k' *
      (w l * (c * p k * q k') ^ (l + 2) / ((l + 1) * (l + 2))))
      (f k * g k' * ∑' l : ℕ, w l * (c * p k * q k') ^ (l + 2) / ((l + 1) * (l + 2))) := by
    intro k k'
    rcases (hf k).lt_or_eq with hfk | hfk
    · rcases (hg k').lt_or_eq with hgk | hgk
      · have hy : 0 ≤ c * p k * q k' := mul_nonneg (mul_nonneg hc (hp k).le) (hq k').le
        exact ((hw _ hy (h1 k k' hfk hgk)).hasSum).mul_left _
      · simp only [← hgk, mul_zero, zero_mul]; exact hasSum_zero
    · simp only [← hfk, zero_mul]; exact hasSum_zero
  convert hasSum_sum fun k (_ : k ∈ univ) => hasSum_sum fun k' (_ : k' ∈ univ) => hterm k k'
    using 1
  funext l
  rw [show w l * c ^ (l + 2) * (∑ k, f k * p k ^ (l + 2)) * (∑ k, g k * q k ^ (l + 2)) /
      ((l + 1) * (l + 2)) = w l * c ^ (l + 2) / ((l + 1) * (l + 2)) *
      ((∑ k, f k * p k ^ (l + 2)) * (∑ k, g k * q k ^ (l + 2))) by ring,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  ring

omit [Fintype β] [DecidableEq β] [DecidableEq K] in
/-- `c^j ⟨p^j⟩_r ⟨q^j⟩_s = ∑_{κκ'} (n_(r,κ) n_(s,κ') / (n_r n_s)) (c p_κ q_κ')^j`. -/
theorem soft_moment_sum (p q : K → ℝ) (n : β × K → ℝ) (r s : β) (c : ℝ) (j : ℕ) :
    c ^ j * degreeMoment p n r j * degreeMoment q n s j =
      ∑ k, ∑ k', n (r, k) * n (s, k') / (coarseSize n r * coarseSize n s) *
        (c * p k * q k') ^ j := by
  unfold degreeMoment
  rw [show c ^ j * ((∑ k, n (r, k) * p k ^ j) / coarseSize n r) *
      ((∑ k, n (s, k) * q k ^ j) / coarseSize n s) =
      c ^ j / (coarseSize n r * coarseSize n s) *
        ((∑ k, n (r, k) * p k ^ j) * (∑ k, n (s, k) * q k ^ j)) by ring,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  ring

omit [Fintype β] [DecidableEq β] [DecidableEq K] in
/-- The series of a block pair written with the moments `⟨κ^{l+2}⟩`:
`∑_l w_l c^{l+2} (∑_κ n_(r,κ) p_κ^{l+2}) (∑_κ n_(s,κ) q_κ^{l+2}) / ((l+1)(l+2))
 = n_r n_s ∑_l w_l c^{l+2} ⟨p^{l+2}⟩_r ⟨q^{l+2}⟩_s / ((l+1)(l+2))`. -/
theorem soft_tsum_moment (w : ℕ → ℝ) (p q : K → ℝ) (n : β × K → ℝ) (c : ℝ) {r s : β}
    (hr : coarseSize n r ≠ 0) (hs : coarseSize n s ≠ 0) :
    ∑' l : ℕ, w l * c ^ (l + 2) * (∑ k, n (r, k) * p k ^ (l + 2)) *
        (∑ k, n (s, k) * q k ^ (l + 2)) / ((l + 1) * (l + 2)) =
      coarseSize n r * coarseSize n s * ∑' l : ℕ, w l * c ^ (l + 2) *
        degreeMoment p n r (l + 2) * degreeMoment q n s (l + 2) / ((l + 1) * (l + 2)) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  unfold degreeMoment
  field_simp

omit [DecidableEq β] [DecidableEq K] in
/-- Eq. (10) at a matrix of the classical form `x_ab = n_a n_b c_rs p_κ q_κ'` with
`c_rs p_κ q_κ' ≤ 1` for the labels present, expanded by Eq. (4):
`∑_ab n_a n_b H(x_ab/(n_a n_b)) = ∑ x - ∑ x ln c - ∑ x ln p - ∑ x ln q
 - ∑_rs ∑_l c_rs^{l+2} (∑_κ n_(r,κ) p_κ^{l+2}) (∑_κ n_(s,κ) q_κ^{l+2}) / ((l+1)(l+2))`. -/
theorem soft_sum_entropy_simple {n : β × K → ℝ} (hn : ∀ a, 0 ≤ n a) {c : β → β → ℝ}
    (hc : ∀ r s, 0 ≤ c r s) {p q : K → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    {X : β × K → β × K → ℝ} (hX : ∀ a b, X a b = n a * n b * (c a.1 b.1 * p a.2 * q b.2))
    (h1 : ∀ a b, 0 < n a → 0 < n b → c a.1 b.1 * p a.2 * q b.2 ≤ 1) :
    ∑ a, ∑ b, n a * n b * binEntropy (X a b / (n a * n b)) =
      ∑ a, ∑ b, X a b - ∑ a, ∑ b, X a b * log (c a.1 b.1) - ∑ a, ∑ b, X a b * log (p a.2) -
        ∑ a, ∑ b, X a b * log (q b.2) -
        ∑ r, ∑ s, ∑' l : ℕ, c r s ^ (l + 2) * (∑ k, n (r, k) * p k ^ (l + 2)) *
          (∑ k, n (s, k) * q k ^ (l + 2)) / ((l + 1) * (l + 2)) := by
  have hpt : ∀ a b, n a * n b * binEntropy (X a b / (n a * n b)) =
      X a b - X a b * log (c a.1 b.1) - X a b * log (p a.2) - X a b * log (q b.2) -
        n a * n b * ∑' l : ℕ, (c a.1 b.1 * p a.2 * q b.2) ^ (l + 2) / ((l + 1) * (l + 2)) := by
    intro a b
    rw [hX]
    refine soft_term_simple (mul_nonneg (hn a) (hn b)) (hc _ _) (hp _) (hq _) fun h => ?_
    refine h1 a b (lt_of_le_of_ne (hn a) fun ha => ?_) (lt_of_le_of_ne (hn b) fun hb => ?_)
    · rw [← ha, zero_mul] at h; exact lt_irrefl _ h
    · rw [← hb, mul_zero] at h; exact lt_irrefl _ h
  simp only [hpt, Finset.sum_sub_distrib]
  congr 1
  rw [soft_sum_prod]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have h := soft_hasSum_pair (fun _ => 1)
    (fun y h0 h1 => by simpa using (hasSum_pow_div_mul_add_one_binEntropy h0 h1).summable)
    (fun k => hn (r, k)) (fun k => hn (s, k)) hp hq (hc r s)
    (fun k k' hk hk' => h1 (r, k) (s, k') hk hk')
  simp only [one_mul] at h
  exact h.tsum_eq.symm

/-- For a series with weights `|w_l| ≤ 1` and terms `0 ≤ t_l ≤ B`,
`|∑_l w_l t_l / ((l+1)(l+2))| ≤ B`, since `∑_{l ≥ 1} 1/(l(l+1)) = 1`. -/
theorem soft_abs_tsum_le {w t : ℕ → ℝ} (hw : ∀ l, |w l| ≤ 1) (ht : ∀ l, 0 ≤ t l) {B : ℝ}
    (hB : ∀ l, t l ≤ B) : |∑' l : ℕ, w l * t l / ((l + 1) * (l + 2))| ≤ B := by
  have hD : ∀ l : ℕ, (0 : ℝ) < (l + 1) * (l + 2) := fun l => by positivity
  have h1 : HasSum (fun l : ℕ => (1 : ℝ) / ((l + 1) * (l + 2))) 1 := by
    simpa using hasSum_pow_div_mul_add_one_binEntropy (x := 1) zero_le_one le_rfl
  have hB' : HasSum (fun l : ℕ => B * (1 / ((l + 1) * (l + 2)))) (B * 1) := h1.mul_left B
  have hle : ∀ l : ℕ, ‖w l * t l / ((l + 1) * (l + 2))‖ ≤ B * (1 / ((l + 1) * (l + 2))) := by
    intro l
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hD l), abs_of_nonneg (ht l), mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (hD l).le
    calc |w l| * t l ≤ 1 * t l := mul_le_mul_of_nonneg_right (hw l) (ht l)
      _ ≤ B := by rw [one_mul]; exact hB l
  have hs : Summable fun l : ℕ => ‖w l * t l / ((l + 1) * (l + 2))‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hle hB'.summable
  calc |∑' l : ℕ, w l * t l / ((l + 1) * (l + 2))|
      = ‖∑' l : ℕ, w l * t l / ((l + 1) * (l + 2))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' l : ℕ, ‖w l * t l / ((l + 1) * (l + 2))‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' l : ℕ, B * (1 / ((l + 1) * (l + 2))) := hs.tsum_le_tsum hle hB'.summable
    _ = B := by rw [hB'.tsum_eq, mul_one]

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (16)** (`eq:ssdu`): at the classical limit (15), the entropy (10) equals the right-hand
side of Eq. (16), when every argument of `H` is at most `1` (Eq. (19)) for the expected degrees
present in the blocks. -/
theorem equation16 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softSimpleEntropy n (classicalLimit κ n e) = softSimpleClassical κ n e := by
  obtain ⟨⟨hsym, h13, h14⟩, -⟩ := equation15 hp
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  have hn_r : ∀ r, coarseSize n r ≠ 0 := fun r =>
    (soft_coarseSize_pos hp.size_nonneg (by rw [hp.consistent]; exact hR r)).ne'
  have hX : ∀ a b, classicalLimit κ n e a b =
      n a * n b * (e a.1 b.1 / (rowSum e a.1 * rowSum e b.1) * κ a.2 * κ b.2) := by
    intro a b; simp only [classicalLimit]; ring
  have h1 : ∀ a b, 0 < n a → 0 < n b →
      e a.1 b.1 / (rowSum e a.1 * rowSum e b.1) * κ a.2 * κ b.2 ≤ 1 := by
    intro a b ha hb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (mul_pos (hR _) (hR _))]
    exact h19 a.1 b.1 a.2 b.2 ha hb
  have hcol : ∀ b, ∑ a, classicalLimit κ n e a b = κ b.2 * n b := fun b => by
    simp only [hsym _ b]; exact h14 b
  have key := soft_sum_entropy_simple hp.size_nonneg
    (c := fun r s => e r s / (rowSum e r * rowSum e s))
    (fun r s => div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hR s)).le)
    hp.degree_pos hp.degree_pos hX h1
  have hE : ∑ a, ∑ b, classicalLimit κ n e a b = ∑ r, ∑ s, e r s := by
    simpa using soft_sum_block _ e (fun _ _ => (1 : ℝ)) h13
  have hL := soft_sum_block _ e (fun r s => log (e r s / (rowSum e r * rowSum e s))) h13
  have hS : ∀ r s, ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      (∑ k, n (r, k) * κ k ^ (l + 2)) * (∑ k, n (s, k) * κ k ^ (l + 2)) / ((l + 1) * (l + 2)) =
      coarseSize n r * coarseSize n s * ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s => by
      simpa only [one_mul] using soft_tsum_moment (fun _ => 1) κ κ n
        (e r s / (rowSum e r * rowSum e s)) (hn_r r) (hn_r s)
  beta_reduce at key hL
  unfold softSimpleEntropy softSimpleClassical
  rw [key, hE, hL, soft_sum_log_row n κ _ h14, soft_sum_log_col n κ _ hcol]
  simp only [hS]
  ring

omit [DecidableEq β] [DecidableEq K] in
/-- **Eqs. (17)-(18)** (`eq:sparse_limit`, `eq:ssdu_sparse`): if every term of the sum in (16)
satisfies `n_r n_s (e_rs/(e_r e_s))^{l+1} ⟨κ^{l+1}⟩_r ⟨κ^{l+1}⟩_s ≤ ε e_rs` (Eq. (17), with `≪`
made `≤ ε`), then (16) and (18) differ by at most `ε E`. -/
theorem equation18 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    {ε : ℝ} (h17 : ∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) :
    |softSimpleClassical κ n e - softSimpleSparse κ n e| ≤ ε * ((∑ r, ∑ s, e r s) / 2) := by
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  have hcs : ∀ r, 0 ≤ coarseSize n r := fun r => Finset.sum_nonneg fun k _ => hp.size_nonneg (r, k)
  have hM : ∀ r j, 0 ≤ degreeMoment κ n r j := fun r j =>
    div_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp.size_nonneg _) (pow_nonneg (hp.degree_pos k).le _)) (hcs r)
  have hc : ∀ r s, 0 ≤ e r s / (rowSum e r * rowSum e s) := fun r s =>
    div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hR s)).le
  -- each block pair contributes at most `ε e_rs`
  have hterm : ∀ r s, |coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * degreeMoment κ n r (l + 2) *
        degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))| ≤ ε * e r s := by
    intro r s
    rw [← tsum_mul_left]
    rw [tsum_congr fun l : ℕ => show coarseSize n r * coarseSize n s *
        ((e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * degreeMoment κ n r (l + 2) *
          degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) =
        1 * (coarseSize n r * coarseSize n s * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
          degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2)) / ((l + 1) * (l + 2)) by ring]
    exact soft_abs_tsum_le (w := fun _ => 1) (fun _ => by simp)
      (fun l => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hcs r) (hcs s))
        (pow_nonneg (hc r s) _)) (hM r _)) (hM s _)) (h17 r s)
  have hdiff : softSimpleClassical κ n e - softSimpleSparse κ n e =
      -((1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * degreeMoment κ n r (l + 2) *
          degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) := by
    unfold softSimpleClassical softSimpleSparse; ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |∑ r, ∑ s, coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * degreeMoment κ n r (l + 2) *
          degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))|
      ≤ (1 / 2) * ∑ r, ∑ s, |coarseSize n r * coarseSize n s *
        ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) * degreeMoment κ n r (l + 2) *
          degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))| := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (1 / 2) * ∑ r, ∑ s, ε * e r s := by
        gcongr with r _ s _
        exact hterm r s
    _ = ε * ((∑ r, ∑ s, e r s) / 2) := by
        simp only [← Finset.mul_sum]; ring

omit [DecidableEq β] [DecidableEq K] in
/-- In the limit (18), the partition and the expected degrees contribute independent terms
(`claim:independent_terms`): for a fixed block matrix, (18) depends on the expected degrees only
through the numbers `N_κ` of vertices of each expected degree. -/
theorem independent_terms (κ : K → ℝ) {n n' : β × K → ℝ} (e : β → β → ℝ)
    (hN : ∀ k, ∑ r, n (r, k) = ∑ r, n' (r, k)) :
    softSimpleSparse κ n e = softSimpleSparse κ n' e := by
  simp only [softSimpleSparse, hN]

omit [DecidableEq β] in
/-- The last term of Eq. (18) as a Kullback–Leibler divergence, and as a mutual information
(`claim:kl_dc`): with `p_rs = e_rs / 2E` and `p_r = e_r / 2E`,
`(1/2) ∑_rs e_rs ln (e_rs / (e_r e_s)) = E ∑_rs p_rs ln (p_rs / (p_r p_s)) - E ln (2E)`; the sum
is the Kullback–Leibler divergence of `p` from `p_r p_s`, and, `e` being symmetric, the mutual
information of the blocks at the two ends of a random edge. -/
theorem kl_dc {e : β → β → ℝ} (he : ∀ r s, 0 ≤ e r s) (hE : 0 < ∑ r, ∑ s, e r s)
    (hrow : ∀ r s, 0 < e r s → 0 < rowSum e r * rowSum e s) :
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) =
      ((∑ r, ∑ s, e r s) / 2) *
          ∑ r, ∑ s, (e r s / ∑ t, ∑ u, e t u) *
            log ((e r s / ∑ t, ∑ u, e t u) /
              ((rowSum e r / ∑ t, ∑ u, e t u) * (rowSum e s / ∑ t, ∑ u, e t u))) -
        ((∑ r, ∑ s, e r s) / 2) * log (∑ r, ∑ s, e r s) := by
  have hS0 : (∑ r, ∑ s, e r s) ≠ 0 := hE.ne'
  -- termwise: `E p_rs ln (p_rs / (p_r p_s)) = (1/2) e_rs ln (e_rs / (e_r e_s)) + (1/2) e_rs ln 2E`
  have key : ∀ r s, ((∑ r, ∑ s, e r s) / 2) * ((e r s / ∑ t, ∑ u, e t u) *
      log ((e r s / ∑ t, ∑ u, e t u) /
        ((rowSum e r / ∑ t, ∑ u, e t u) * (rowSum e s / ∑ t, ∑ u, e t u)))) =
      (1 / 2) * (e r s * log (e r s / (rowSum e r * rowSum e s))) +
        (1 / 2) * (e r s * log (∑ r, ∑ s, e r s)) := by
    intro r s
    rcases (he r s).lt_or_eq with h | h
    · have hRR := hrow r s h
      have hRr : rowSum e r ≠ 0 := left_ne_zero_of_mul hRR.ne'
      have hRs : rowSum e s ≠ 0 := right_ne_zero_of_mul hRR.ne'
      rw [show (e r s / ∑ t, ∑ u, e t u) /
          ((rowSum e r / ∑ t, ∑ u, e t u) * (rowSum e s / ∑ t, ∑ u, e t u)) =
          e r s / (rowSum e r * rowSum e s) * ∑ t, ∑ u, e t u by field_simp,
        log_mul (div_pos h hRR).ne' hS0]
      field_simp
    · rw [← h]; simp
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, key, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- `∑_k k^l e^{-μ} μ^k / k!` converges, since `k^l ≤ l! e^k`. -/
private theorem poisson_summable (l : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable fun k : ℕ => (k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial) := by
  have hP : ∀ k : ℕ, 0 ≤ exp (-μ) * μ ^ k / k.factorial := fun k =>
    div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hμ k)) (by positivity)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hP k)) (fun k => ?_)
    ((summable_pow_div_factorial (exp 1 * μ)).mul_left (l.factorial * exp (-μ)))
  have h1 : (k : ℝ) ^ l ≤ l.factorial * exp 1 ^ k := by
    have := pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) l
    rw [div_le_iff₀ (by positivity)] at this
    rw [exp_one_pow]
    linarith
  calc (k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial)
      ≤ (l.factorial * exp 1 ^ k) * (exp (-μ) * μ ^ k / k.factorial) :=
        mul_le_mul_of_nonneg_right h1 (hP k)
    _ = l.factorial * exp (-μ) * ((exp 1 * μ) ^ k / k.factorial) := by rw [mul_pow]; ring

/-- The Poisson probabilities add up to `1`. -/
private theorem poisson_zero (μ : ℝ) :
    ∑' k : ℕ, (k : ℝ) ^ 0 * (exp (-μ) * μ ^ k / k.factorial) = 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (exp (-μ))
  rw [← exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun k => by ring

/-- `(x + 1)^l ≤ 2^l (x^l + 1)` for `x ≥ 0`. -/
private theorem add_one_pow_le {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    (x + 1) ^ l ≤ 2 ^ l * (x ^ l + 1) := by
  rcases le_total x 1 with h | h
  · calc (x + 1) ^ l ≤ 2 ^ l := pow_le_pow_left₀ (by linarith) (by linarith) l
      _ ≤ 2 ^ l * (x ^ l + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx l])
  · calc (x + 1) ^ l ≤ (2 * x) ^ l := pow_le_pow_left₀ (by linarith) (by linarith) l
      _ = 2 ^ l * x ^ l := mul_pow 2 x l
      _ ≤ 2 ^ l * (x ^ l + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Poisson expected degrees have `⟨κ^l⟩ = O(⟨κ⟩^l)` (`claim:poisson`): for each `l` there is `C`
with `∑_k k^l e^{-μ} μ^k / k! ≤ C μ^l` for every mean `μ ≥ 1`. -/
theorem poisson_moment_le (l : ℕ) :
    ∃ C : ℝ, ∀ μ : ℝ, 1 ≤ μ →
      ∑' k : ℕ, (k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial) ≤ C * μ ^ l := by
  induction l with
  | zero => exact ⟨1, fun μ _ => by rw [poisson_zero, pow_zero, mul_one]⟩
  | succ l ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 ^ l * (C + 1), fun μ hμ => ?_⟩
    have hμ0 : 0 ≤ μ := by linarith
    have hP : ∀ k : ℕ, 0 ≤ exp (-μ) * μ ^ k / k.factorial := fun k =>
      div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hμ0 k)) (by positivity)
    -- `E[X^{l+1}] = μ E[(X+1)^l]`, by the shift `k = j + 1`
    have hshift : ∑' k : ℕ, (k : ℝ) ^ (l + 1) * (exp (-μ) * μ ^ k / k.factorial) =
        μ * ∑' k : ℕ, ((k : ℝ) + 1) ^ l * (exp (-μ) * μ ^ k / k.factorial) := by
      rw [(poisson_summable (l + 1) hμ0).tsum_eq_zero_add, ← tsum_mul_left]
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero l), zero_mul, zero_add]
      refine tsum_congr fun k => ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    -- `(X+1)^l ≤ 2^l (X^l + 1)`
    have hle : ∀ k : ℕ, ((k : ℝ) + 1) ^ l * (exp (-μ) * μ ^ k / k.factorial) ≤
        2 ^ l * ((k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial)) +
          2 ^ l * ((k : ℝ) ^ 0 * (exp (-μ) * μ ^ k / k.factorial)) := by
      intro k
      calc ((k : ℝ) + 1) ^ l * (exp (-μ) * μ ^ k / k.factorial)
          ≤ 2 ^ l * ((k : ℝ) ^ l + 1) * (exp (-μ) * μ ^ k / k.factorial) :=
            mul_le_mul_of_nonneg_right (add_one_pow_le (Nat.cast_nonneg k) l) (hP k)
        _ = _ := by ring
    have hs1 := (poisson_summable l hμ0).mul_left (2 ^ l)
    have hs0 := (poisson_summable 0 hμ0).mul_left (2 ^ l)
    have hsum : ∑' k : ℕ, ((k : ℝ) + 1) ^ l * (exp (-μ) * μ ^ k / k.factorial) ≤
        2 ^ l * (C * μ ^ l) + 2 ^ l * 1 := by
      calc ∑' k : ℕ, ((k : ℝ) + 1) ^ l * (exp (-μ) * μ ^ k / k.factorial)
          ≤ ∑' k : ℕ, (2 ^ l * ((k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial)) +
              2 ^ l * ((k : ℝ) ^ 0 * (exp (-μ) * μ ^ k / k.factorial))) :=
            Summable.tsum_le_tsum hle
              (Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hP k)) hle
                (hs1.add hs0)) (hs1.add hs0)
        _ = 2 ^ l * ∑' k : ℕ, (k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial) +
              2 ^ l * ∑' k : ℕ, (k : ℝ) ^ 0 * (exp (-μ) * μ ^ k / k.factorial) := by
            rw [Summable.tsum_add hs1 hs0, tsum_mul_left, tsum_mul_left]
        _ ≤ 2 ^ l * (C * μ ^ l) + 2 ^ l * 1 := by
            rw [poisson_zero]
            gcongr
            exact hC μ hμ
    have hμl : 1 ≤ μ ^ l := one_le_pow₀ hμ
    rw [hshift]
    calc μ * ∑' k : ℕ, ((k : ℝ) + 1) ^ l * (exp (-μ) * μ ^ k / k.factorial)
        ≤ μ * (2 ^ l * (C * μ ^ l) + 2 ^ l * 1) := mul_le_mul_of_nonneg_left hsum hμ0
      _ ≤ μ * (2 ^ l * (C * μ ^ l) + 2 ^ l * μ ^ l) := by gcongr
      _ = 2 ^ l * (C + 1) * μ ^ (l + 1) := by ring

/-- With `⟨κ^l⟩_r = ⟨κ⟩_r^l` (`claim:poisson_lhs`), the left-hand side of Eq. (17) is
`e_rs^{l+1} / (n_r n_s)^l`, which is at most `ε^l e_rs` when `e_rs ≤ ε n_r n_s`. -/
theorem poisson_lhs {nr ns er es ers ε : ℝ} (hnr : 0 < nr) (hns : 0 < ns) (her : 0 < er)
    (hes : 0 < es) (hers : 0 ≤ ers) (l : ℕ) :
    nr * ns * (ers / (er * es)) ^ (l + 1) * (er / nr) ^ (l + 1) * (es / ns) ^ (l + 1) =
        ers ^ (l + 1) / (nr * ns) ^ l ∧
      (0 ≤ ε → ers ≤ ε * (nr * ns) → ers ^ (l + 1) / (nr * ns) ^ l ≤ ε ^ l * ers) := by
  have hN : 0 < nr * ns := mul_pos hnr hns
  refine ⟨?_, fun hε hle => ?_⟩
  · have := hnr.ne'; have := hns.ne'; have := her.ne'; have := hes.ne'
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, eq_div_iff (by positivity)]
    field_simp
    ring
  · have hq : ers / (nr * ns) ≤ ε := by rw [div_le_iff₀ hN]; linarith
    have hq0 : 0 ≤ ers / (nr * ns) := div_nonneg hers hN.le
    calc ers ^ (l + 1) / (nr * ns) ^ l = (ers / (nr * ns)) ^ l * ers := by
          rw [div_pow, pow_succ]; field_simp
      _ ≤ ε ^ l * ers := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq l) hers

/-- For a power law `n_κ ∝ κ^{-γ}`, the `l`-th moment diverges exactly when `l ≥ γ - 1`
(`claim:powerlaw`). -/
theorem powerlaw_moment_diverges (l γ : ℝ) :
    ¬ Summable (fun k : ℕ => (k : ℝ) ^ l * (k : ℝ) ^ (-γ)) ↔ γ - 1 ≤ l := by
  have h : Summable (fun k : ℕ => (k : ℝ) ^ l * (k : ℝ) ^ (-γ)) ↔
      Summable (fun k : ℕ => (k : ℝ) ^ (l - γ)) := by
    rw [← summable_nat_add_iff 1, ← summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (l - γ)) 1]
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ l * ((k + 1 : ℕ) : ℝ) ^ (-γ)) =
        fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (l - γ) := by
      funext k
      rw [sub_eq_add_neg, rpow_add (by positivity)]
    rw [heq]
  rw [h, Real.summable_nat_rpow]
  constructor <;> intro h' <;> [linarith [not_lt.1 h']; exact not_lt.2 (by linarith)]

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (19)** (`eq:kk_const`): the argument `e_rs κ κ' / (e_r e_s)` of `H` is at most `1`
exactly when `κ κ' ≤ e_r e_s / e_rs`, and the series of block pair `(r, s)` in Eq. (16) converges
exactly when this holds for every pair of expected degrees present in `r` and in `s`; the text
after Eq. (19) says "Eq. (18) will only converge", the series being that of Eq. (16).

Departure from the paper: the paper argues from the domain of `H` ("only defined for arguments in
the range `0 ≤ x ≤ 1`"); `Real.binEntropy` is defined on all of `ℝ`, so the convergence is proved
from the series itself, `∑_{l ≥ 1} x^{l+1}/(l(l+1))` converging exactly when `x ≤ 1`. -/
theorem equation19 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    {r s : β} (hrs : 0 < e r s) :
    (∀ k k', (e r s * κ k * κ k' / (rowSum e r * rowSum e s) ≤ 1 ↔
      κ k * κ k' ≤ rowSum e r * rowSum e s / e r s)) ∧
    (Summable (fun l : ℕ => (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) ↔
      ∀ k k', 0 < n (r, k) → 0 < n (s, k') → κ k * κ k' ≤ rowSum e r * rowSum e s / e r s) := by
  have hR : ∀ r, 0 < rowSum e r := hp.rowSum_pos
  have hRR : 0 < rowSum e r * rowSum e s := mul_pos (hR r) (hR s)
  have part1 : ∀ k k', (e r s * κ k * κ k' / (rowSum e r * rowSum e s) ≤ 1 ↔
      κ k * κ k' ≤ rowSum e r * rowSum e s / e r s) := by
    intro k k'
    rw [div_le_one hRR, le_div_iff₀ hrs, show κ k * κ k' * e r s = e r s * κ k * κ k' by ring]
  refine ⟨part1, ?_⟩
  have hc0 : 0 ≤ e r s / (rowSum e r * rowSum e s) := div_nonneg hrs.le hRR.le
  have hcs : ∀ t, 0 < coarseSize n t := fun t =>
    soft_coarseSize_pos hp.size_nonneg (by rw [hp.consistent]; exact hR t)
  have hy0 : ∀ k k', 0 ≤ e r s / (rowSum e r * rowSum e s) * κ k * κ k' := fun k k' =>
    mul_nonneg (mul_nonneg hc0 (hp.degree_pos k).le) (hp.degree_pos k').le
  have hpart : ∀ k k', (e r s / (rowSum e r * rowSum e s) * κ k * κ k' ≤ 1 ↔
      κ k * κ k' ≤ rowSum e r * rowSum e s / e r s) := by
    intro k k'
    rw [← part1, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hwt : ∀ k k', 0 ≤ n (r, k) * n (s, k') / (coarseSize n r * coarseSize n s) := fun k k' =>
    div_nonneg (mul_nonneg (hp.size_nonneg _) (hp.size_nonneg _))
      (mul_pos (hcs r) (hcs s)).le
  -- each term of the series is a nonnegative combination, over the labels present, of the
  -- terms of the series of `H`
  have hexp : ∀ l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
      degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) =
      ∑ k, ∑ k', n (r, k) * n (s, k') / (coarseSize n r * coarseSize n s) *
        ((e r s / (rowSum e r * rowSum e s) * κ k * κ k') ^ (l + 2) / ((l + 1) * (l + 2))) := by
    intro l
    rw [soft_moment_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  have hnn : ∀ (l : ℕ) k k', 0 ≤ n (r, k) * n (s, k') / (coarseSize n r * coarseSize n s) *
      ((e r s / (rowSum e r * rowSum e s) * κ k * κ k') ^ (l + 2) / ((l + 1) * (l + 2))) :=
    fun l k k' => mul_nonneg (hwt k k') (div_nonneg (pow_nonneg (hy0 k k') _) (by positivity))
  simp only [hexp]
  constructor
  · intro hsum k k' hk hk'
    rw [← hpart, ← Real.summable_pow_div_mul_add_one_iff (hy0 k k')]
    have hw : 0 < n (r, k) * n (s, k') / (coarseSize n r * coarseSize n s) :=
      div_pos (mul_pos hk hk') (mul_pos (hcs r) (hcs s))
    rw [← summable_mul_left_iff hw.ne']
    refine Summable.of_nonneg_of_le (fun l => hnn l k k') (fun l => ?_) hsum
    calc n (r, k) * n (s, k') / (coarseSize n r * coarseSize n s) *
          ((e r s / (rowSum e r * rowSum e s) * κ k * κ k') ^ (l + 2) / ((l + 1) * (l + 2)))
        ≤ ∑ k'', n (r, k) * n (s, k'') / (coarseSize n r * coarseSize n s) *
          ((e r s / (rowSum e r * rowSum e s) * κ k * κ k'') ^ (l + 2) / ((l + 1) * (l + 2))) :=
          Finset.single_le_sum (fun k'' _ => hnn l k k'') (mem_univ k')
      _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ k'', n (r, k) * n (s, k'') /
            (coarseSize n r * coarseSize n s) *
            ((e r s / (rowSum e r * rowSum e s) * κ k * κ k'') ^ (l + 2) / ((l + 1) * (l + 2))))
          (fun k _ => Finset.sum_nonneg fun k'' _ => hnn l k k'') (mem_univ k)
  · intro h
    refine summable_sum fun k _ => summable_sum fun k' _ => ?_
    rcases (hp.size_nonneg (r, k)).lt_or_eq with hk | hk
    · rcases (hp.size_nonneg (s, k')).lt_or_eq with hk' | hk'
      · exact ((Real.summable_pow_div_mul_add_one_iff (hy0 k k')).2
          ((hpart k k').2 (h k k' hk hk'))).mul_left _
      · simp [← hk']
    · simp [← hk]

section Directed

variable (κin κout : K → ℝ)

/-- The classical limit of the directed ensemble, Eq. (20):
`x_(r,κ⁻,κ⁺),(s,κ'⁻,κ'⁺) = e_rs n n' κ⁺ κ'⁻ / (e_r⁺ e_s⁻)`, the refined label `k` carrying the
expected in-degree `κin k` and out-degree `κout k`. -/
noncomputable def classicalLimitDirected (n : β × K → ℝ) (e : β → β → ℝ) :
    β × K → β × K → ℝ :=
  fun a c => e a.1 c.1 * n a * n c * κout a.2 * κin c.2 /
    (rowSum e a.1 * ∑ t, e t c.1)

/-- The directed form of Eq. (10): `∑_ab n_a n_b H(x_ab / (n_a n_b))`. -/
noncomputable def softDirectedEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ) (x : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, n a * n b * binEntropy (x a b / (n a * n b))

/-- The right-hand side of Eq. (21). -/
noncomputable def softDirectedClassical (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  ∑ r, ∑ s, e r s - ∑ k, (∑ r, n (r, k)) * κout k * log (κout k) -
    ∑ k, (∑ r, n (r, k)) * κin k * log (κin k) -
    ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * ∑ t, e t s)) -
    ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
        degreeMoment κout n r (l + 2) * degreeMoment κin n s (l + 2) / ((l + 1) * (l + 2))

/-- The standing assumptions of the directed soft ensemble. -/
structure SoftParamsDirected (n : β × K → ℝ) (e : β → β → ℝ) : Prop where
  size_nonneg : ∀ a, 0 ≤ n a
  in_pos : ∀ k, 0 < κin k
  out_pos : ∀ k, 0 < κout k
  nonneg : ∀ r s, 0 ≤ e r s
  out_pos' : ∀ r, 0 < rowSum e r
  in_pos' : ∀ s, 0 < ∑ t, e t s
  out_consistent : ∀ r, ∑ k, κout k * n (r, k) = rowSum e r
  in_consistent : ∀ s, ∑ k, κin k * n (s, k) = ∑ t, e t s

/-- The directed soft ensemble is the directed standard ensemble on the refined blocks
`(r, κ⁻, κ⁺)`, so Eq. (9) holds for it (`claim:dir_soft`, "an expression equivalent to
Eq. (10)"). -/
theorem equation10_directed {V : Type*} [Fintype V] [DecidableEq V] (b : V → β) (d : V → K)
    {e : β × K → β × K → ℕ}
    (h : ∀ a c, e a c ≤ blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c) :
    compactDirected (blockSize (fun i => (b i, d i))) e -
        ∑ a, ∑ c, log (1 + blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c) ≤
      log (digraphCount (fun i => (b i, d i)) e) ∧
    log (digraphCount (fun i => (b i, d i)) e) ≤
      compactDirected (blockSize (fun i => (b i, d i))) e :=
  equation9 _ h

/-- The directed form of Eq. (10) as a function of a real matrix agrees with Eq. (9) at natural
block counts. -/
theorem softDirectedEntropy_cast {ι : Type*} [Fintype ι] (n : ι → ℕ) (e : ι → ι → ℕ) :
    softDirectedEntropy (fun a => (n a : ℝ)) (fun a c => (e a c : ℝ)) = compactDirected n e :=
  rfl

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (20)** (`eq:dcorr`): the directed classical limit satisfies the constraints exactly,
`∑_{κκ'} x = e_rs`, out-degrees `∑_c x_ac = κ⁺ n_a`, in-degrees `∑_a x_ac = κ⁻ n_c`, and has the
Boltzmann form `n_a n_c exp (-(λ_rs + μ⁺_a + μ⁻_c))`. -/
theorem equation20 {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParamsDirected κin κout n e) :
    (∀ r s, ∑ k, ∑ k', classicalLimitDirected κin κout n e (r, k) (s, k') = e r s) ∧
      (∀ a, ∑ c, classicalLimitDirected κin κout n e a c = κout a.2 * n a) ∧
      (∀ c, ∑ a, classicalLimitDirected κin κout n e a c = κin c.2 * n c) ∧
      ∀ a c, 0 < e a.1 c.1 → classicalLimitDirected κin κout n e a c =
        n a * n c * exp (-(log (rowSum e a.1 * (∑ t, e t c.1) / e a.1 c.1) +
          -log (κout a.2) + -log (κin c.2))) := by
  have hR : ∀ r, rowSum e r ≠ 0 := fun r => (hp.out_pos' r).ne'
  have hC : ∀ s, ∑ t, e t s ≠ 0 := fun s => (hp.in_pos' s).ne'
  refine ⟨fun r s => ?_, fun a => ?_, fun c => ?_, fun a c hac => ?_⟩
  · calc ∑ k, ∑ k', classicalLimitDirected κin κout n e (r, k) (s, k')
        = e r s / (rowSum e r * ∑ t, e t s) *
            ((∑ k, κout k * n (r, k)) * (∑ k', κin k' * n (s, k'))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [classicalLimitDirected]; ring
      _ = e r s := by
          rw [hp.out_consistent, hp.in_consistent]
          field_simp [hR r, hC s]
  · calc ∑ c, classicalLimitDirected κin κout n e a c
        = ∑ s, ∑ k', classicalLimitDirected κin κout n e a (s, k') := Fintype.sum_prod_type _
      _ = ∑ s, κout a.2 * n a / rowSum e a.1 * e a.1 s / (∑ t, e t s) *
            ∑ k', κin k' * n (s, k') := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [classicalLimitDirected]; ring
      _ = ∑ s, κout a.2 * n a / rowSum e a.1 * e a.1 s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hp.in_consistent]
          field_simp [hC s]
      _ = κout a.2 * n a := by
          rw [← Finset.mul_sum]
          change κout a.2 * n a / rowSum e a.1 * rowSum e a.1 = κout a.2 * n a
          field_simp [hR a.1]
  · calc ∑ a, classicalLimitDirected κin κout n e a c
        = ∑ r, ∑ k, classicalLimitDirected κin κout n e (r, k) c := Fintype.sum_prod_type _
      _ = ∑ r, κin c.2 * n c / (∑ t, e t c.1) * e r c.1 / rowSum e r *
            ∑ k, κout k * n (r, k) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [classicalLimitDirected]; ring
      _ = ∑ r, κin c.2 * n c / (∑ t, e t c.1) * e r c.1 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hp.out_consistent]
          field_simp [hR r]
      _ = κin c.2 * n c := by
          rw [← Finset.mul_sum]
          field_simp [hC c.1]
  · have h1 : 0 < rowSum e a.1 * (∑ t, e t c.1) / e a.1 c.1 :=
      div_pos (mul_pos (hp.out_pos' _) (hp.in_pos' _)) hac
    rw [show -(log (rowSum e a.1 * (∑ t, e t c.1) / e a.1 c.1) + -log (κout a.2) +
          -log (κin c.2)) =
        -log (rowSum e a.1 * (∑ t, e t c.1) / e a.1 c.1) + log (κout a.2) + log (κin c.2) by ring,
      exp_add, exp_add, exp_neg, exp_log h1, exp_log (hp.out_pos _), exp_log (hp.in_pos _)]
    simp only [classicalLimitDirected]
    field_simp [hR a.1, hC c.1, hac.ne']

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (20)** (`eq:dcorr`), its derivation: a solution of the constraints
`∑_{κκ'} x = e_rs`, `∑_c x_ac = κ⁺ n_a` and `∑_a x_ac = κ⁻ n_c` of the Boltzmann form
`x_ac = n_a n_c exp (-(λ_rs + μ⁺_a + μ⁻_c))` is the directed classical limit (20). The
out-degree constraint gives `exp (-μ⁺_(r,κ)) = κ⁺ c_r`, the in-degree constraint
`exp (-μ⁻_(s,κ')) = κ'⁻ d_s` (for the labels present), and the block constraint
`exp (-λ_rs) c_r d_s = e_rs / (e⁺_r e⁻_s)`. -/
theorem equation20_derivation {n : β × K → ℝ} {e : β → β → ℝ}
    (hp : SoftParamsDirected κin κout n e) {x : β × K → β × K → ℝ}
    (h13 : ∀ r s, ∑ k, ∑ k', x (r, k) (s, k') = e r s)
    (hrow : ∀ a, ∑ c, x a c = κout a.2 * n a) (hcol : ∀ c, ∑ a, x a c = κin c.2 * n c)
    {lam : β → β → ℝ} {muOut muIn : β × K → ℝ}
    (hB : ∀ a c, x a c = n a * n c * exp (-(lam a.1 c.1 + muOut a + muIn c))) :
    ∀ a c, x a c = classicalLimitDirected κin κout n e a c := by
  have hx' : ∀ a c, x a c = n a * n c * exp (-lam a.1 c.1) * exp (-muOut a) * exp (-muIn c) := by
    intro a c
    rw [hB, show -(lam a.1 c.1 + muOut a + muIn c) = -lam a.1 c.1 + -muOut a + -muIn c by ring,
      exp_add, exp_add]
    ring
  -- out-degrees: `n_a exp (-μ⁺_a) = n_a κ⁺ c_r`
  obtain ⟨u, hu⟩ := soft_boltzmann_row (L := fun r s => exp (-lam r s))
    (E := fun a => exp (-muOut a)) (G := fun c => exp (-muIn c)) hp.out_pos hx' hrow
  -- in-degrees, on the transposed matrix: `n_c exp (-μ⁻_c) = n_c κ⁻ d_s`
  obtain ⟨v, hv⟩ := soft_boltzmann_row (x := fun c a => x a c) (L := fun s r => exp (-lam r s))
    (E := fun c => exp (-muIn c)) (G := fun a => exp (-muOut a)) hp.in_pos
    (fun c a => by rw [hx']; ring) hcol
  -- the block constraint: `exp (-λ_rs) c_r d_s = e_rs / (e⁺_r e⁻_s)`
  exact soft_boltzmann_block (C := fun s => ∑ t, e t s) (fun r => (hp.out_pos' r).ne')
    (fun s => (hp.in_pos' s).ne') hp.out_consistent hp.in_consistent
    (L := fun r s => exp (-lam r s)) (E := fun a => exp (-muOut a))
    (G := fun c => exp (-muIn c)) hx' hu hv h13

omit [DecidableEq β] [DecidableEq K] in
/-- **Eq. (21)** (`eq:dsmdu`): at the directed classical limit (20), the directed entropy equals
the right-hand side of Eq. (21), when every argument of `H` is at most `1`. -/
theorem equation21 {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParamsDirected κin κout n e)
    (h : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κout k * κin k' ≤ rowSum e r * ∑ t, e t s) :
    softDirectedEntropy n (classicalLimitDirected κin κout n e) =
      softDirectedClassical κin κout n e := by
  obtain ⟨h13, hrow, hcol, -⟩ := equation20 κin κout hp
  have hR : ∀ r, 0 < rowSum e r := hp.out_pos'
  have hC : ∀ s, 0 < ∑ t, e t s := hp.in_pos'
  have hn_r : ∀ r, coarseSize n r ≠ 0 := fun r =>
    (soft_coarseSize_pos hp.size_nonneg (by rw [hp.out_consistent]; exact hR r)).ne'
  have hX : ∀ a b, classicalLimitDirected κin κout n e a b =
      n a * n b * (e a.1 b.1 / (rowSum e a.1 * ∑ t, e t b.1) * κout a.2 * κin b.2) := by
    intro a b; simp only [classicalLimitDirected]; ring
  have h1 : ∀ a b, 0 < n a → 0 < n b →
      e a.1 b.1 / (rowSum e a.1 * ∑ t, e t b.1) * κout a.2 * κin b.2 ≤ 1 := by
    intro a b ha hb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (mul_pos (hR _) (hC _))]
    exact h a.1 b.1 a.2 b.2 ha hb
  have key := soft_sum_entropy_simple hp.size_nonneg
    (c := fun r s => e r s / (rowSum e r * ∑ t, e t s))
    (fun r s => div_nonneg (hp.nonneg r s) (mul_pos (hR r) (hC s)).le)
    hp.out_pos hp.in_pos hX h1
  have hE : ∑ a, ∑ b, classicalLimitDirected κin κout n e a b = ∑ r, ∑ s, e r s := by
    simpa using soft_sum_block _ e (fun _ _ => (1 : ℝ)) h13
  have hL := soft_sum_block _ e (fun r s => log (e r s / (rowSum e r * ∑ t, e t s))) h13
  have hS : ∀ r s, ∑' l : ℕ, (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
      (∑ k, n (r, k) * κout k ^ (l + 2)) * (∑ k, n (s, k) * κin k ^ (l + 2)) /
        ((l + 1) * (l + 2)) =
      coarseSize n r * coarseSize n s * ∑' l : ℕ, (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
        degreeMoment κout n r (l + 2) * degreeMoment κin n s (l + 2) / ((l + 1) * (l + 2)) :=
    fun r s => by
      simpa only [one_mul] using soft_tsum_moment (fun _ => 1) κout κin n
        (e r s / (rowSum e r * ∑ t, e t s)) (hn_r r) (hn_r s)
  beta_reduce at key hL
  unfold softDirectedEntropy softDirectedClassical
  rw [key, hE, hL, soft_sum_log_row n κout _ hrow, soft_sum_log_col n κin _ hcol]
  simp only [hS]
  ring

end Directed

/-- The standing assumptions of the soft ensemble have an instance: two blocks of two vertices of
expected degree `1`, with `e_rs = 1` for every pair of blocks; the arguments of `H` in Eq. (16) are
then `1/4 ≤ 1`, as Eq. (19) asks. -/
theorem softParams_example :
    SoftParams (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 2 × Fin 1 => (2 : ℝ))
      (fun _ _ : Fin 2 => (1 : ℝ)) where
  size_nonneg _ := by norm_num
  degree_pos _ := by norm_num
  symm _ _ := rfl
  nonneg _ _ := by norm_num
  rowSum_pos _ := by simp [rowSum]
  consistent _ := by simp [rowSum]

/-- The standing assumptions of the directed soft ensemble have an instance: two blocks of two
vertices of expected in- and out-degree `1`, with `e_rs = 1` for every ordered pair of blocks. -/
theorem softParamsDirected_example :
    SoftParamsDirected (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 2 × Fin 1 => (2 : ℝ)) (fun _ _ : Fin 2 => (1 : ℝ)) where
  size_nonneg _ := by norm_num
  in_pos _ := by norm_num
  out_pos _ := by norm_num
  nonneg _ _ := by norm_num
  out_pos' _ := by simp [rowSum]
  in_pos' _ := by simp
  out_consistent _ := by simp [rowSum]
  in_consistent _ := by simp

end Peixoto2012
