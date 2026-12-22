# Audit of the paper and the formalization

Paper: T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Phys. Rev. E 85, 056122 (2012),
arXiv:1112.6028. The published article is arXiv:1112.6028v3; the later versions v4 (29 September
2012) and v5 (11 November 2013) correct Eqs. (43) and (22) without comment (E6, E2). The audit was
made against the LaTeX source of v5 and checked against the published article: every other finding
is in both. The formalization states the corrected Eqs. (22) and (43). Equation numbers are the
published ones, (1)–(66). The paper has no numbered theorems: its claims in running text are named
by the labels of [`paper_routes.tsv`](paper_routes.tsv), TeX labels where the source has them and labels of this
formalization otherwise.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: the exact counts of Secs. III–V, the
  entropies with explicit bounds on the errors of Stirling's approximation and of the sparse
  limits, the soft degree-corrected ensembles and their maxima, the configurations and the
  probabilities of Sec. V, the log-likelihood of Sec. VI, its sampler, its greedy update and its
  bias. Section 9 lists what is not formalized: the empirical results and the statements without
  precise content.
- The exact counts of Eqs. (2), (8), (23) and (27) are proved from the counts of the root library
  of the collection, `NetworkScience.Count` of lean4-netsci, which were formalized from this
  paper and are stated for its multigraphs, simple graphs and digraphs; bridges identify their
  block counts and block sizes with this library's ([`blockEdges_simpleAdj_eq`](../../Peixoto2012/SimpleGraphs/Count.lean#L172),
  [`blockEdges_digraphAdj_eq`](../../Peixoto2012/SimpleGraphs/Count.lean#L182), [`blockEdges_adj_eq`](../../Peixoto2012/Multigraphs/Count.lean#L311), [`blockSize_eq_networkScience`](../../Peixoto2012/SimpleGraphs/Count.lean#L90)).
- The results that the paper cites in its derivations are proved in
  [`Peixoto2012/External/`](../../Peixoto2012/External) (Section 2): Bickel and Chen's likelihood modularity, King's count of the
  configurations of a multigraph, Treves and Panzeri's bias of the mutual information, and the
  connectivity of simple graphs with given degrees under switchings (Taylor).
- Sec. V rests on an assumption that the paper calls "not a rigorous assumption": the numbers of
  parallel edges and of self-loops are independent. By the maintainer's decision, the exact
  ingredients (the laws (36), (47), (51), the counts (37)–(39), (42), the exact forms of (35)) are
  proved, the expansions (48), (49), (52), (56), (57) are proved as asymptotics for fixed degrees,
  and Eqs. (50), (53), (58), (59) are proved to be the value of the heuristic that the paper
  computes. Nothing claims that the heuristic approximates the number of graphs.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Peixoto2012/Challenge.lean`](../../palomar/Peixoto2012/Challenge.lean), restates the exact counts, the entropies
  (5) and (24), the count of configurations (39) and the soft ensemble's (12), (15), (16) in
  Mathlib's vocabulary; Comparator accepts the Solution.
- Eq. (8) is stated both as printed (self-loops allowed) and for loopless directed graphs (E1);
  Eqs. (22) and (43) as arXiv v5 and v4 correct them (E2, E6); Eqs. (25) and (49) with misprints
  corrected (E3, E9); Eq. (60) as `-2 S` plus a term of the degrees (E12). Every other statement
  is formalized as printed, with the readings of Section 6.
- The proofs follow the paper's derivations, with the departures of Section 7: the expansions of
  Sec. V are computed on exact products of factors instead of the paper's misprinted Stirling form
  (E8), and inside a block with the law of a pairing instead of the law (36) (E7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Eq. (8) counts self-loops, which the paper's simple graphs forbid. E2: the published Eq. (22) counts `n_r²/2` places for an edge inside a block, for `n_r (n_r + 1)/2` (corrected in arXiv v5). E3: Eq. (25) lacks the factor `1/2` of its last sum. E6: the published Eq. (43) has `e_r e_s` for `e_r⁺ e_s⁻` (corrected in arXiv v4). E8: Stirling's approximation is printed as `ln x! ≈ (x - 1/2) ln x - x`, the form of `ln (x - 1)!`. E9: Eq. (49) has `1/e_rs` for `1/e_rr`. E13: the target of the sampler is written as a sum |
| Gaps | E7: inside a block the paper applies the law (36) of a bijection, where the half-edges are paired among themselves. E14: Eq. (64) leaves the number of samples unstated, and its independence assumption fails for the symmetric counts of an undirected network |
| Imprecise claims | E4: the probability of multiple edges does not vanish at a fixed mean degree. E5: the difference between the hard and soft ensembles grows with the degrees rather than disappearing. E10: Eqs. (50), (53), (58) include the pairs `i = j` that (45) excludes. E12: Eq. (60) is `-2 S`, not `-S`, up to terms of the degrees |
| Missing hypotheses | none |
| Redundant hypotheses | none in the paper (Section 5 lists the hypotheses of Lean statements that the proofs do not use) |
| Use of cited results | E11: reference [40] is a paper on Boolean functions; the comparisons with Bender and Canfield have no source for directed graphs, and the one for multigraphs could not be confirmed. E14: Treves and Panzeri's bias is applied with an unstated number of samples |
| Typos | E15 |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The likelihood modularity: the profile of the Bernoulli blockmodel's log-likelihood | after Eq. (5): Eq. (5) "has been derived by other means … as a log-likelihood" | Bickel, Chen, *PNAS* 106 (2009) | [`External.BickelChen2009.profile`](../../Peixoto2012/External/BickelChen2009/Basic.lean#L90) | the maximum of a Bernoulli log-likelihood, by Gibbs' inequality `ln t ≤ t - 1`, one pair of blocks at a time |
| The configurations of a multigraph: `∏_i k_i! / (∏_{i<j} w_ij! ∏_i w_ii! 2^{w_ii})` | Sec. V: multigraphs are not equiprobable in the configuration model; Sec. V C: `m!` fewer configurations for `m` parallel edges | King, *Phys. Rev. E* 70 (2004); Newman (2010) | [`External.King2004.card_pairings_makes`](../../Peixoto2012/External/King2004/Basic.lean#L46) | the formalization's own: the count of pairings by class pairs ([`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/f30a273e667a811c7f18eae034a322fc6eee9eca/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L543)), with the vertex of each half-edge as its class |
| The upward bias `(X - 1)(Y - 1)/(2N) + O(1/N²)` of the plug-in mutual information | Eq. (64) | Treves, Panzeri, *Neural Comput.* 7 (1995) | [`External.TrevesPanzeri1995.bias`](../../Peixoto2012/External/TrevesPanzeri1995/Basic.lean#L420) | the expansion of the plug-in entropy (Miller 1955, Harris 1975): Taylor's expansion of `t ln t` to third order with a fourth-order remainder, and the central moments of a binomial proportion |
| Simple graphs with the same degrees are connected by switchings | Sec. VI A: the edge-swap chain is ergodic | Taylor, in *Combinatorial Mathematics VIII* (1981); Eggleton, Holton (1981); Coolen et al. (2009) | [`External.Taylor1981.switching_connected`](../../Peixoto2012/External/Taylor1981/Basic.lean#L315) | the formalization's own exchange argument, by induction on the edges of `G` that are not edges of `H` |

The paper uses each of them through its statement only. King's article, Taylor's chapter and
Treves and Panzeri's article were not readable here (publishers' paywalls); their statements were
checked against later restatements, named in each source's README: Fosdick et al., *SIAM Rev.* 60
(2018), for King; Bereg and Ito, *J. Inf. Process.* 25 (2017), Theorem 4, for the switchings;
Panzeri and Treves, *Network* 7 (1996), Eqs. (5)–(7), for the bias. The arguments that prove them
are therefore not their sources' own, except for Bickel and Chen's.

### Proved in lean4-karrer2011: Karrer and Newman (2011)

Secs. III A, III B and VI compare the paper's expressions with the log-likelihoods of Karrer and
Newman, *Phys. Rev. E* 83, 016107 (2011), whose formalization,
[lean4-karrer2011](https://github.com/formal-network-science/lean4-karrer2011), this repository
requires. The comparisons use its theorems ([`Peixoto2012/KarrerNewman.lean`](../../Peixoto2012/KarrerNewman.lean)):

| Result | Where the paper uses it | Theorem of `Karrer2011/` |
| --- | --- | --- |
| The maximized log-likelihood of the standard blockmodel, `L(G \| g)/2` plus a term of the multigraph | after Eq. (7): its last term "is compatible with" Karrer and Newman's ([`karrer_ndc`](../../Peixoto2012/KarrerNewman.lean#L50)) | [`Karrer2011.equation6`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/StandardSBM.lean#L333) |
| The same for the degree-corrected blockmodel | after Eq. (18) ([`karrer_dc`](../../Peixoto2012/KarrerNewman.lean#L73)) | [`Karrer2011.equation23`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/DegreeCorrected.lean#L630) |
| `κ_r = ∑_s m_rs` | Eq. (60) with `L = 0` is their objective ([`L0_karrer_objectiveDC`](../../Peixoto2012/KarrerNewman.lean#L95)), and [`karrer_dc`](../../Peixoto2012/KarrerNewman.lean#L73) | [`Karrer2011.equation12`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/StandardSBM.lean#L690) |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Stirling's approximation of a binomial coefficient, `ln C(N, m) ≅ N H(m/N)` | Eqs. (5), (9), (24), (28) | [`stirling_binom`](../../Peixoto2012/SimpleGraphs/Standard.lean#L71): `N H(m/N) - ln (N + 1) ≤ ln C(N, m) ≤ N H(m/N)`, from the largest term of the binomial expansion ([`Real.log_choose_le_mul_binEntropy`](../../Peixoto2012/Basic/Analysis/SpecialFunctions/BinaryEntropy.lean#L285), [`Real.mul_binEntropy_sub_log_le_log_choose`](../../Peixoto2012/Basic/Analysis/SpecialFunctions/BinaryEntropy.lean#L311)) |
| Stirling's approximation `ln n! ≅ n ln n - n` | Eqs. (40), (43), and after (41) | Mathlib's `Stirling.le_log_factorial_stirling` and the monotonicity of `Stirling.stirlingSeq`: `0 ≤ ln n! - (n ln n - n) ≤ 1 + ln (1 + n)` |
| The series of `-ln (1 - x)` | Eqs. (4), (6), (16), (25), (33) | Mathlib's `Real.hasSum_pow_div_log_of_abs_lt_one`, as [`Real.hasSum_pow_div_mul_add_one_binEntropy`](../../Peixoto2012/Basic/Analysis/SpecialFunctions/BinaryEntropy.lean#L79) and, at `-x`, [`Real.hasSum_neg_one_pow_mul_pow_div_mul_add_one`](../../Peixoto2012/Basic/Analysis/SpecialFunctions/BinaryEntropy.lean#L130) |
| The number of combinations with repetition | Eq. (22) | Mathlib's `Nat.multichoose` and `Sym.card_sym_eq_multichoose`, as [`multichoose_card`](../../Peixoto2012/Multigraphs/Count.lean#L38) |
| Lagrange multipliers for linear constraints | Eqs. (12), (30) | [`lagr_multipliers`](../../Peixoto2012/SimpleGraphs/SoftMaximum.lean#L24), from Mathlib's `Submodule.mem_span_of_iInf_ker_le_ker` |
| The number `(e - 1)!!` of pairings of `e` half-edges | Eqs. (38), (39), (47) | [`Equiv.Perm.card_isPairing`](https://github.com/formal-network-science/lean4-netsci/blob/f30a273e667a811c7f18eae034a322fc6eee9eca/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L167), [`Equiv.Perm.card_isPairing_classPairCount`](https://github.com/formal-network-science/lean4-netsci/blob/f30a273e667a811c7f18eae034a322fc6eee9eca/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L490), in the root library of the collection ([`NetworkScience.ForMathlib.Combinatorics.Pairing`](https://github.com/formal-network-science/lean4-netsci/blob/f30a273e667a811c7f18eae034a322fc6eee9eca/NetworkScience/ForMathlib/Combinatorics/Pairing.lean)) |
| The variance of the binomial distribution, and Chebyshev's inequality | Sec. II, the equivalence of the ensembles | Mathlib's `bernsteinPolynomial.variance`, in [`canonical_equiv`](../../Peixoto2012/Canonical.lean#L37) |
| Detailed balance of the Metropolis–Hastings rule with a symmetric proposal | Sec. VI A | [`mh_detailed_balance`](../../Peixoto2012/Detection/Sampler.lean#L308), proved directly |
| An ergodic finite chain converges to its stationary law | Sec. VI A, "after equilibrium is reached" | [`mh_converges`](../../Peixoto2012/Detection/Sampler.lean#L430), from [`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44) of the package MarkovChains (Doeblin's contraction); the kernel is primitive by [`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Period/Basic.lean#L102) of the same package |
| The moments of the Poisson law | Sec. III B, `⟨κ^l⟩ = O(⟨κ⟩^l)` | [`poisson_moment_le`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L671), from Touchard's polynomials bounded by the Bell numbers |
| The `p`-series | Sec. III B, the moments of a power law | Mathlib's `Real.summable_nat_rpow`, in [`powerlaw_moment_diverges`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L747) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Bickel, Chen (2009) | after Eq. (5) | correct: Eq. (5) is the large-block form of the likelihood modularity, whose pairs inside a block number `n_r (n_r - 1)` ([`bickel_chen`](../../Peixoto2012/Canonical.lean#L166)) |
| King (2004), Newman (2010) | Secs. V, V C | correct ([`king_mfact`](../../Peixoto2012/HardConstraints/Configurations.lean#L179), [`config_multi_not_equi`](../../Peixoto2012/HardConstraints/Configurations.lean#L401)) |
| Treves, Panzeri (1995) | Eq. (64) | applied loosely: the number of samples is not stated, and the counts `e_rs` of an undirected network are not independent (E14) |
| Taylor (1981), Eggleton, Holton (1981), Coolen et al. (2009) | Sec. VI A | correct; the paper does not address aperiodicity, which holds ([`mh_ergodic`](../../Peixoto2012/Detection/Sampler.lean#L419)) |
| Bianconi (2009) | Sec. V B: Eq. (50) "compatible … up to a trivial constant" | correct: the constant is `1/4` ([`bianconi_constant`](../../Peixoto2012/HardConstraints/Heuristic.lean#L285)) |
| Bender, Canfield (1978), cited as [40] | Sec. V B, V B 1, V C | mis-cited, and the comparisons for directed graphs and for multigraphs are not supported (E11) |
| Wormald (1981) | Sec. V C | consistent: Eq. (58) at `B = 1` ([`wormald1981`](../../Peixoto2012/HardConstraints/Heuristic.lean#L369)) has the form of the asymptotic count of multigraphs with given degrees, a self-loop counting two, as Greenhill and McKay (2013) state it; Wormald's article was not read |
| Bender (1974) | Sec. V C 1 | consistent: Eq. (59) at `B = 1` ([`bc1974`](../../Peixoto2012/HardConstraints/Heuristic.lean#L509)) has the form of the asymptotic count of nonnegative integer matrices with given row and column sums, as Greenhill and McKay (2013) state it; Bender's article was not read |
| Janson (2009) | Sec. V B, the range `max k = o(√N)` of the formula of Bender and Canfield | correct (its Corollary 1.4); a claim about the literature, not formalized (Section 9) |

The other citations give context: the history of blockmodels and community detection (Holland et
al., Fienberg et al., Faust and Wasserman, Anderson et al., Doreian et al., Brandes et al.,
Fortunato, Newman and Girvan, Reichardt and White, Guimerà and Amaral, Ball et al., Reichardt et
al., Decelle et al.), the entropies of network ensembles (Bianconi, Anand and
Bianconi, Castellano et al., Strauss, Burda et al., Park and Newman, Palla et al., Biely and
Thurner, Fronczak et al., Jeong et al., Foster et al.), the counting of graphs with given degrees
(Wormald 1999, McKay and Wormald 1990, Erdős and Gallai, Del Genio et al.), the configuration model
(Bollobás, Newman et al., Newman 2003), exponential random graphs and consistency (Holland and
Leinhardt, Wasserman and Pattison, Zhao et al.), information theory (Cover and Thomas), Markov chain
Monte Carlo (Metropolis et al., Hastings), and benchmarks (Lancichinetti et al., Radicchi et al.).
Karrer and Newman's rewriting of the objectives as Kullback–Leibler divergences, which the paper
recalls after Eqs. (7) and (18), is proved directly ([`kl_ndc`](../../Peixoto2012/SimpleGraphs/Standard.lean#L509), [`kl_dc`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L613)).

## 3. Errors and gaps in the paper

### E1. Eq. (8): the directed count includes self-loops

TeX lines 333–346: for directed graphs, `Ω = ∏_rs Ω_rs` with `Ω_rs = C(n_r n_s, e_rs)` and
"`Ω_rr ≡ Ω_rs|_{s=r}`". The paper's simple graphs have "no parallel edges or self-loops allowed"
(TeX 162–163), and the undirected count (1) leaves them out (`C(C(n_r, 2), e_rr/2)`). `C(n_r², e_rr)`
counts the `n_r` pairs `(i, i)` as places for an edge: with `n_r = 1` and `e_rr = 1` it gives `1`,
while no loopless directed graph has an edge inside a block of one vertex. The loopless count is
`C(n_r (n_r - 1), e_rr)`. The printed formula is right for directed graphs with at most one edge
from each vertex to each vertex and self-loops allowed. Eq. (9) is unaffected to leading order: its
error for loopless graphs is at most `∑_r e_rr (1 + ln n_r) / (n_r - 1)` more.

[`equation8`](../../Peixoto2012/SimpleGraphs/Count.lean#L206) states the printed count for directed graphs with self-loops, [`equation8_loopless`](../../Peixoto2012/SimpleGraphs/Count.lean#L217)
the count without them, and [`equation9`](../../Peixoto2012/SimpleGraphs/Standard.lean#L599), [`equation9_loopless`](../../Peixoto2012/SimpleGraphs/Standard.lean#L620) the entropies of both, as the
maintainer decided.

### E2. Eq. (22) in the published article: the places inside a block

Published Eq. (22): `Ω_rr = ((n_r n_r/2, e_rr/2))`. A multigraph edge inside block `r` is placed
on one of the unordered pairs `{i, j}` of its vertices, `i = j` included: there are
`((n_r, 2)) = n_r (n_r + 1)/2` of them, not `n_r²/2`, which is not an integer for odd `n_r`. With
`n_r = 1` and one self-loop (`e_rr = 2`) there is one multigraph; the printed formula has
`((1/2, 1))`. arXiv v5 (TeX 567) prints `Ω_rr = ((((n_r, 2)), e_rr/2))`, the exact count, without
a note of the change. Eq. (24) uses `n_r²` on the diagonal as an approximation, which holds with
either form; [`equation22_diag`](../../Peixoto2012/Multigraphs/Count.lean#L303) and [`equation23`](../../Peixoto2012/Multigraphs/Count.lean#L406) state the corrected count, and [`equation24`](../../Peixoto2012/Multigraphs/Standard.lean#L210)'s
error bound includes the difference (its term `∑_r e_rr/(2 n_r)`).

### E3. Eq. (25): the factor `1/2` of the last sum

TeX lines 583–586: for `e_rs ≤ n_r n_s`, `S_m = E - (1/2) ∑_rs e_rs ln (e_rs/(n_r n_s)) + ∑_rs n_r n_s
∑_l (-1)^{l+1} x^{l+1}/(l (l+1))`, `x = e_rs/(n_r n_s)`. Expanding each term
`(1/2) (n_r n_s + e_rs) H(n_r n_s/(n_r n_s + e_rs))` of Eq. (24) gives the last sum with the factor
`1/2`, as the corresponding Eq. (33) has it (TeX 655). For one pair of blocks with
`n_r n_s = 100` and `e_rs = 60`, the term of Eq. (24) is `52.925`, the expansion with `1/2` gives
`52.925`, and the printed form `60.525`. The approximation (26), which drops the sum, is unaffected.
The error is a misprint: one reading is intended. [`equation25`](../../Peixoto2012/Multigraphs/Standard.lean#L327) states the corrected identity.

### E4. After Eq. (26): "the probability of observing multiple edges vanishes"

TeX lines 594–595: in the sparse limit "the entropy is identical to the simple graph ensemble,
since the probability of observing multiple edges vanishes". At a fixed mean degree it does not.
With one block of `n` vertices and `m = cn` edges, the multigraphs have `N = n (n + 1)/2` places, and
the fraction of them that repeat no edge is `C(N, m)/((N, m)) = ∏_{j<m} (N - j)/(N + j)`, which
tends to `exp(-2c²) = exp(-⟨k⟩²/2)`: `0.1358` for `c = 1` at `n = 10³`. The expected number of
repeated edges is of order `∑_rs e_rs²/(n_r n_s)`, which stays bounded, not small. What holds is
that the two entropies differ by `O(∑_rs e_rs²/(n_r n_s))`, the order of the term that Eq. (26)
drops, which is small against the entropy itself: Eq. (26) is the same expression as Eq. (7), as the
paper says. The probability vanishes when `∑_rs e_rs²/(n_r n_s) → 0`.

[`multi_simple_same`](../../Peixoto2012/Multigraphs/Count.lean#L478) proves that the fraction of multigraphs that repeat no edge is at least
`1 - ∑_rs e_rs²/(n_r n_s)`, and [`multi_simple_same_entropy`](../../Peixoto2012/Multigraphs/Count.lean#L523) that their entropies differ by at most
`∑_rs e_rs²/(n_r n_s)` (Section 7).

### E5. After Eq. (41): the hard and soft ensembles "become equivalent"

TeX lines 799–810: "`S_gsu - S_c = 2E + ∑_k N_k ln k! - ∑_κ N_κ κ ln κ`. This difference
disappears if the individual degrees are large enough so that Stirling's approximation can be
used, i.e. `ln k! ≈ k ln k - k`, and we have that `k_i = κ_i` for all vertices. Thus, in the sparse
limit, but with sufficiently large degrees, the simple graph and multigraph ensembles with soft
constraints, and the configuration ensemble with hard constraints become equivalent." With
`k_i = κ_i` and `∑_i k_i = 2E`, the difference is `∑_i (ln k_i! - (k_i ln k_i - k_i))`, each term
`(1/2) ln (2π k_i) + O(1/k_i)`: it grows with the degrees, and linearly with the number of
vertices, rather than disappearing. What vanishes is its part at the order of Stirling's leading
terms, and it is small against the entropies themselves, of order `E ln N`. TeX 898–904 make the
same claim for `⟨k²⟩_r ≫ ⟨k⟩_r`. Garlaschelli, den Hollander, Roccaverde, *J. Phys. A* 50, 015001
(2017), arXiv:1603.08759, expect, without a proof, the relative entropy per vertex of the two
ensembles to stay positive, and finite for large degrees, which they write "would contradict the
claim made in the same reference that, if all degrees become large (but still in the sparse
regime), the two ensembles become equivalent". [`diff_vanishes`](../../Peixoto2012/HardConstraints/Configurations.lean#L753) proves the
exact difference, with `0 ≤ ∑_i (ln k_i! - (k_i ln k_i - k_i)) ≤ ∑_i (1 + ln (1 + k_i))`.

### E6. Eq. (43) in the published article: `e_r e_s` for `e_r⁺ e_s⁻`

Published Eq. (43): `S_cd = -E - ∑ N_{k⁺} ln k⁺! - ∑ N_{k⁻} ln k⁻! - ∑_rs e_rs ln (e_rs/(e_r e_s))`.
In a directed graph the half-edges of block `r` are its `e_r⁺ = ∑_s e_rs` out-half-edges and its
`e_r⁻ = ∑_s e_sr` in-half-edges, and Stirling's approximation of the count of Sec. V A 1 gives
`ln (e_rs/(e_r⁺ e_s⁻))`; `e_r` is not defined for directed graphs. arXiv v4 (TeX 823) prints
`e_r⁺ e_s⁻`, without a note of the change. [`equation43`](../../Peixoto2012/HardConstraints/Configurations.lean#L873) states the corrected form, with explicit
error bounds.

### E7. Sec. V B: the law (36) inside a block

TeX lines 833–836, with 740–745: `Ξ_rr ≈ ∏_{i>j} [P^rr_ij(0) + P^rr_ij(1)] × ∏_i P^r_nl(i)`, with
`P^rs_ij(m)` the hypergeometric law (36). That law is the law of the number of edges between `i`
and `j` when the `e_rs` half-edges of block `r` that lead to `s` are matched one to one with the
`e_rs` half-edges of `s` that lead to `r`. Inside a block the `e_rr` half-edges are paired among
themselves, and the number of edges between `i` and `j` has the law of a uniform pairing: with
`e_rr = 8` half-edges and two at each of `i` and `j`, it is `0`, `1`, `2` with probabilities
`17/35`, `16/35`, `2/35` (by enumeration of the `105` pairings), where the law (36) with
`e_rs = 8` gives `15/28`, `3/7`, `1/28`. The paper's expansion (48) still holds inside a block,
with `e_rr` for `e_rs`: the two laws differ in `ln [P(0) + P(1)]` at relative order `1/e_rr`, so
the law of a pairing has the same leading term `-(2/e_rr²) C(a, 2) C(b, 2)`, and Eqs. (50), (58)
stand.

[`equation48_diag`](../../Peixoto2012/HardConstraints/Expansions.lean#L918) and [`equation56_diag`](../../Peixoto2012/HardConstraints/Expansions.lean#L1162) prove the expansions inside a block for the law of a pairing
([`withinPairProb`](../../Peixoto2012/HardConstraints/Probabilities.lean#L514)), from its factorial moments and the Bonferroni inequalities (Section 7).

### E8. Sec. V B and V C: the form of Stirling's approximation

TeX lines 848–849 and 952–953: "applying Stirling's approximation up to logarithmic terms, i.e.
`ln x! ≈ (x - 1/2) ln x - x`". That is the form of `ln Γ(x) = ln (x - 1)!`; for `ln x!` it is
`(x + 1/2) ln x - x + (1/2) ln 2π`. The difference `ln x! - ((x - 1/2) ln x - x)` grows like
`ln x + (1/2) ln 2π`: it is `2.55`, `3.92`, `5.52`, `7.83` at `x = 5`, `20`, `100`, `1000`. Used
literally, the printed form would change the coefficients of the expansions. The expansions (48),
(49) (with E9), (56), (57) are right: they agree with the exact probabilities. Without the
remainder of Stirling's series, a truncation "up to logarithmic terms" does not control the errors
`O(1/e³)` and `O(1/e²)` that they state.

The formalization computes each expansion on the exact product of factors, `1 + c/n + O(1/n²)` or
`O(1/n)`, that the factorial ratio is for fixed degrees (Section 7).

### E9. Eq. (49): `1/e_rs` for `1/e_rr`

TeX line 856: `ln P^r_nl(i) ≈ -(1/e_rs) C(k'_i, 2) + O(1/e_rr²)`. The self-loops of `i` are inside
block `r`, and the exact `P_nl` of Eq. (47) gives `-(1/e_rr) C(k'_i, 2)`: the ratio of the two is
`1.0015` at `e_rr = 1000`, `k = 2`, and `1.0005` at `e_rr = 10⁴`, `k = 5`. The derivation of
Eq. (50) uses `e_rr`. The error is a misprint. [`equation49`](../../Peixoto2012/HardConstraints/Expansions.lean#L982) states the corrected expansion.

### E10. Eqs. (50), (53), (58): the pairs `i = j`

TeX lines 834–836 and 868–872: Eq. (45) takes the product over the pairs `i > j` of block `r`, and
Eq. (50) writes its sum over the vertices of the block as `(1/4) n_r² (⟨k²⟩_r - ⟨k⟩_r)²` times its
factor, which includes the pairs `i = j`. The two differ by
`∑_r (e_rr²/(4 e_r⁴)) ∑_{i ∈ r} (k_i (k_i - 1))²`, a relative correction `O(1/n_r)` for bounded
degrees. The same holds for Eqs. (53) and (58). [`equation50`](../../Peixoto2012/HardConstraints/Heuristic.lean#L227), [`equation53`](../../Peixoto2012/HardConstraints/Heuristic.lean#L414) and [`equation58`](../../Peixoto2012/HardConstraints/Heuristic.lean#L331)
state the heuristic value as the printed formula plus this term; [`equation59`](../../Peixoto2012/HardConstraints/Heuristic.lean#L472) is exact, since
self-loops of directed multigraphs are parallel edges like the others.

### E11. Reference [40] and the comparisons at `B = 1`

TeX lines 876–880, 922–926 and 976–979 cite [40], "E. Bender and J. Butler, IEEE Trans. Comput.
C-27, 1180 (1978)". That article, as its DOI 10.1109/TC.1978.1675021 resolves on Crossref, is
"Asymptotic approximations for the number of fanout-free functions", on Boolean functions. The
result described is Bender and Canfield, "The asymptotic number of labeled graphs with given degree
sequences", *J. Combin. Theory Ser. A* 24, 296–307 (1978), <https://doi.org/10.1016/0097-3165(78)90059-6>.

- For simple graphs (TeX 876–880) the comparison is right: at `B = 1`, Eq. (50) is the logarithm
  of `(2E - 1)!!/∏_i k_i! · exp(-λ - λ²)`, `λ = ∑_i C(k_i, 2)/2E`, Bender and Canfield's formula
  with Stirling's form of `ln (2E - 1)!!` ([`bc1978`](../../Peixoto2012/HardConstraints/Heuristic.lean#L269)).
- For directed simple graphs (TeX 922–926) the paper says Eq. (53) "recovers" [40]. Bender and
  Canfield count symmetric matrices, that is undirected graphs; the formula of Eq. (53) at
  `B = 1` ([`bc1978_directed`](../../Peixoto2012/HardConstraints/Heuristic.lean#L491)) is that of zero-diagonal 0-1 matrices with given row and column
  sums, which [40] does not contain.
- For multigraphs (TeX 976–979) the paper says that Eq. (58) "corresponds to the expression derived
  in [40], which does not include the last term, since in that work parallel self-edges are
  effectively counted as contributing degree one". This could not be confirmed. Bender and
  Canfield's article was not readable here. Later work credits it, for nonnegative integer
  matrices, with the symmetric matrices of zero diagonal, that is multigraphs without self-loops
  (McKay and McLeod, arXiv:1108.4496); for those the configuration model gives
  `exp(-λ + λ²)` times `(2E - 1)!!/∏_i k_i!`, not the `exp(λ²)` of Eq. (58) without its last term.
  [`wormald1981`](../../Peixoto2012/HardConstraints/Heuristic.lean#L369) proves the comparison with Wormald (1981), which the paper also makes.

### E12. Eq. (60) is `-2 S`, not `-S`

TeX lines 142–143 and 1012–1016 take the log-likelihood as `L = ln P = -S`, and TeX 1057–1066
write Eq. (60), "where the terms not depending on the block partition `{b_i}` were dropped". With the expected
degrees equal to the degrees, the right-hand side of Eq. (16) is
`S_16 = E - ∑_i k_i ln k_i - (1/2) ∑_rs e_rs ln (e_rs/(e_r e_s)) - (1/2) ∑_rs n_r n_s ∑_l …`, so
Eq. (60) is `-2 S_16 + 2E - 2 ∑_i k_i ln k_i`: twice `-S`, up to a term of the degrees. The factor
`2` is a factor, not one of the dropped terms. Nothing changes: the paper only maximizes Eq. (60)
over partitions of one network. [`equation60`](../../Peixoto2012/Detection/LogLikelihood.lean#L147) states the identity with `-2 S_16`.

### E13. Sec. VI A: the target of the sampler

TeX lines 1137–1141: the Metropolis–Hastings sampler of the test networks computes "`Δp = p' - p`
…, where `p ∝ ∑_ij A_ij e_{b_i, b_j}` is the probability of observing the given network", and
accepts the move if it is positive, otherwise with probability `p'/p`. The target is a sum. Over
the graphs with a given degree sequence such a target varies little (its largest and smallest values differ by at most
the factor `max e/min e`), so the sampled networks would carry almost no block structure, contrary to
the figures. A probability of the canonical blockmodel is a product, `∏_{i<j} w^{A_ij}(1 - w)^{1 - A_ij}`
or `∏_{edges} e_{b_i b_j}`. The text also writes "If `ΔP` is positive" for `Δp`. The acceptance
rule itself is right. [`mh_detailed_balance`](../../Peixoto2012/Detection/Sampler.lean#L308), [`mh_ergodic`](../../Peixoto2012/Detection/Sampler.lean#L419) and [`mh_converges`](../../Peixoto2012/Detection/Sampler.lean#L430) hold for every
positive target `p`.

### E14. Eq. (64): the bias of the log-likelihood

TeX lines 1205–1216: the first term of Eq. (60) is `2E` times the plug-in mutual information of
the block pairs at the ends of an edge ([`first_term_mi`](../../Peixoto2012/Detection/LogLikelihood.lean#L394)), and Treves and Panzeri's bias
`(X - 1)(Y - 1)/(2 N_s)`, "assuming that the fluctuations of the counts in each bin … are
independent", gives `L* ≈ L - (B - 1)²`. The number of samples `N_s` is not stated: `(B - 1)²`
corresponds to `N_s = E`, the bias of the first term being `E (B - 1)²/N_s`.

The assumption does not hold for an undirected network. Its counts are symmetric, `e_rs = e_sr`, so
the `B²` bins are not independent. If the `E` edges are drawn independently, edge `{r, s}` with
probability `π_rs`, the mean of the first term of Eq. (60) exceeds its value at the expected counts
by `B (B - 1)/2 + 1 - ∑_r 2 π_rr/q_r + O(1/E)`, with `q_r = 2 π_rr + ∑_{s ≠ r} π_rs`, by the delta
method; with independent ends, `π_rr = q_r²/4`, this is `B (B - 1)/2`. Simulation gives `3.02 ±
0.04` for `B = 3` with independent ends (the formula: `3`; `(B - 1)² = 4`), and `1.40 ± 0.05`,
`3.82 ± 0.04` for `B = 3` with `π_rr : π_rs` in the ratios `6 : 1` and `1 : 15` (the formula:
`10/7 ≈ 1.43` and `4 - 3/16 ≈ 3.81`). The paper's `(B - 1)²` is the bias of `2E` times the mutual
information of `E` independent ordered pairs. In a directed network, whose first term is
`∑_rs e_rs ln (e_rs/(e_r⁺ e_s⁻)) = E Î - E ln E`, the same assumption gives `(B - 1)²/2`.

[`equation64`](../../Peixoto2012/Detection/Bias.lean#L32) states the bias for `N_s = E` independent samples of the block pair, as the
paper's assumption reads, with Treves and Panzeri's result ([`External.TrevesPanzeri1995.bias`](../../Peixoto2012/External/TrevesPanzeri1995/Basic.lean#L420)). The
undirected bias is checked numerically, not in Lean.

### E15. Typos

- TeX 510: "then Eq. (18) will only converge if"; the series is in Eq. (16), as the previous
  sentence says. Eq. (18) has none.
- TeX 611–612: the directed multigraph entropy (28) is written `S_g`, the simple graphs' symbol,
  for `S_m`.
- TeX 631, Eq. (29): `n_{(n,κ)}` for `n_{(r,κ)}` ([`equation29`](../../Peixoto2012/Multigraphs/SoftDegree.lean#L44)).
- TeX 717: `Ξ_rs` is "the fraction of configurations which correspond to distinct simple graphs or
  multigraphs". For multigraphs it is the mean of `∏ A_ij! ∏ A_ii!!` over the configurations
  (Sec. V C), at least `1` ([`equation35_multigraph`](../../Peixoto2012/HardConstraints/Configurations.lean#L476)).
- TeX 812–818: the directed count uses `∏_r Ω_r` with `Ω_r = e_r!/∏_s e_rs!`, defined for
  undirected half-edges; directed graphs need the factors of the out-half-edges and of the
  in-half-edges, `e_r⁺!/∏_s e_rs!` and `e_s⁻!/∏_r e_rs!`. Eq. (43) has both ([`equation42`](../../Peixoto2012/HardConstraints/Configurations.lean#L810)).
- TeX 864–865 and 959–960: "`⟨k'_i²⟩ = k_i (k_i - 1) e_rs²/e_r²`" is the factorial moment
  `⟨k'_i (k'_i - 1)⟩`; for a binomial `k'`, `⟨k'²⟩ = k (k - 1) p² + k p`. The computation needs
  `⟨C(k', 2)⟩`, so the result is unaffected ([`binomial_k`](../../Peixoto2012/HardConstraints/Probabilities.lean#L549)).
- TeX 895–896: "`⟨k²⟩_r = ⟨k⟩_r`, which is only possible for the uniform degree sequence
  `k_i = 1`": also for degrees in `{0, 1}` ([`sanity`](../../Peixoto2012/HardConstraints/Heuristic.lean#L293)).
- TeX 987, Eq. (59): the directed multigraph entropy is written `S_ghu`, the symbol of the directed
  simple graphs' Eq. (53), for `S_mhu`.
- TeX 1364–1365 and 1476: `e_{(r,k),(s,k)}` and `e_{(r,k),(r,k)}` for `e_{(r,k),(s,k')}`.
- TeX 1427: the caption of Fig. 6 says "intrinsic degree correlations"; the figure shows the
  auxiliary partition of the ensemble with extrinsic correlations, as Figs. 5 and 7 do.
- TeX 1461: "As Fig. 5 shows, the log-likelihood increases steadily with larger `B`": Fig. 5 shows
  partitions; the log-likelihood against `B` is Fig. 7.
- TeX 1469: with blocks of vertices of one degree, "Eq. (16) becomes no longer an approximation,
  since Eq. (17) will also hold exactly". What holds exactly is the classical limit (15), and with
  it (16) equals (10); Eq. (17) is a condition `≪` ([`degree_blocks_exact`](../../Peixoto2012/Detection/LogLikelihood.lean#L238)).

## 4. Missing hypotheses

None. The paper's formulas presuppose the parameters of a nonempty ensemble (`e_rs ≤ n_r n_s`,
symmetric block counts with even diagonal), logarithms of positive numbers, and a maximum inside
the domain where the Lagrange conditions apply; Section 6 lists how the formalization reads them.

## 5. Redundant hypotheses

The paper's statements have no hypothesis that its derivations leave unused. The Lean statements
below are more general than the paper's.

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| [`bc1978_directed`](../../Peixoto2012/HardConstraints/Heuristic.lean#L491), [`bc1974`](../../Peixoto2012/HardConstraints/Heuristic.lean#L509) (Eqs. (53), (59) at `B = 1`) | `k_i ≪ N` | dropped: the formulas agree as identities; the condition concerns the validity of the asymptotic counts, which is not formalized |
| [`equation46`](../../Peixoto2012/HardConstraints/Probabilities.lean#L492) (Eq. (46)) | `e` even | dropped: the product equals Eq. (47)'s expression whenever `2k ≤ e` |
| [`bickel_chen`](../../Peixoto2012/Canonical.lean#L166) (Eq. (5) as a log-likelihood) | the symmetry of the probabilities `w_rs` | dropped |

## 6. How the formalization reads the paper

- **Networks.** The vertices are a finite type `V`, the blocks a finite type `β`, and the partition
  a map `b : V → β`; `n_r = blockSize b r`. A network is its matrix of edge counts `A`
  ([`simpleAdj`](../../palomar/Peixoto2012/Challenge.lean#L72), [`digraphAdj`](../../palomar/Peixoto2012/Challenge.lean#L77), [`IsMultigraph`](../../palomar/Peixoto2012/Challenge.lean#L82)), its block counts `e_rs = blockEdges b A r s`. For
  an undirected network `A_ii` is twice the number of self-loops, so `e_rr` is twice the number of
  edges inside `r`, the paper's convention; for a directed one `e_rr` counts them once. The block
  counts of an undirected network are symmetric with even diagonal ([`IsUndirectedBlockMatrix`](../../palomar/Peixoto2012/Challenge.lean#L111)), and
  add up to `2E` ([`sum_blockEdges_simpleAdj`](../../Peixoto2012/SimpleGraphs/Count.lean#L230), [`sum_blockEdges_multigraph`](../../Peixoto2012/Multigraphs/Count.lean#L551)).
- **The counts.** `Ω` is the number of networks on `V` of the kind considered with block counts
  `e` ([`simpleCount`](../../palomar/Peixoto2012/Challenge.lean#L86), [`digraphCount`](../../palomar/Peixoto2012/Challenge.lean#L91), [`looplessDigraphCount`](../../palomar/Peixoto2012/Challenge.lean#L96), [`multigraphCount`](../../palomar/Peixoto2012/Challenge.lean#L102),
  [`directedMultigraphCount`](../../palomar/Peixoto2012/Challenge.lean#L106)); Eqs. (1), (2), (8), (22), (23), (27) are exact identities for them.
- **`≅` and the sparse limits.** Stirling's approximations are stated with explicit two-sided error
  bounds: Eq. (5) within `∑_rs ln (1 + n_r n_s) + ∑_r e_rr (1 + ln n_r)/(2 (n_r - 1))`, the second
  term being the error of the paper's `n_r²/2` for `C(n_r, 2)` on the diagonal, which it makes
  without comment; Eq. (24) within `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr/(2 n_r)`; Eqs.
  (40), (43) within sums of `1 + ln (1 + e)`. A truncation in a sparse limit is stated with a bound
  on the dropped part: Eq. (7) within `(1/2) ∑_rs e_rs²/(n_r n_s)`, Eq. (26) within
  `(1/4) ∑_rs e_rs²/(n_r n_s)`. A condition `≪` is read `≤ ε` times: under Eq. (17) with `ε`,
  Eqs. (16) and (18) differ by at most `ε E` ([`equation18`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L551)), and so do Eqs. (33) and (18)
  ([`smsu_sparse`](../../Peixoto2012/Multigraphs/SoftDegree.lean#L174)).
- **The soft ensembles.** Their parameters are real: sizes `n_(r,κ) ≥ 0` of the refined blocks
  (an expected degree may be absent from a block), expected degrees `κ > 0`, and a symmetric
  nonnegative block matrix with `∑_κ κ n_(r,κ) = e_r` ([`SoftParams`](../../palomar/Peixoto2012/Challenge.lean#L178)). The entropy (10) is a
  function of a real matrix ([`softSimpleEntropy`](../../palomar/Peixoto2012/Challenge.lean#L148)), equal to Eq. (5) on the refined blocks at
  natural counts ([`equation10`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L41), [`softSimpleEntropy_cast`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L54)). These assumptions have instances ([`softParams_example`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L1035),
  [`softParamsDirected_example`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L1047)).
- **The maxima (12), (30).** "Maximizing … subject to the constraints" is read at a maximizer whose
  entries lie strictly between `0` and `n_a n_c` (for (30), are positive), where the Lagrange
  conditions apply; the multipliers `λ_rs` are symmetric. The hypotheses of
  [`equation12`](../../Peixoto2012/SimpleGraphs/SoftMaximum.lean#L101) can be met ([`equation12_hypotheses_satisfiable`](../../Peixoto2012/SimpleGraphs/SoftMaximum.lean#L166)).
- **The classical limit.** The paper replaces the Fermi factor `1/(exp t + 1)` by `exp (-t)` when
  `exp t ≫ 1` and solves the resulting system. [`fermi_classical`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L173) bounds the replacement,
  `|1/(exp t + 1) - exp (-t)| ≤ exp (-2t)`; [`equation15`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L240) proves that Eq. (15) satisfies the
  constraints exactly and has the Boltzmann form, and [`equation15_derivation`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L291) that it is the only
  solution of that form. The paper presents (15) as an approximate solution of (12)–(14) under its
  stated condition and does not bound its distance to the exact one; neither does the
  formalization.
- **Configurations.** A configuration is a pairing of a finite set `S` of half-edges, an involution
  without fixed points ([`IsPairing`](../../palomar/Peixoto2012/Challenge.lean#L124)), each half-edge owned by a vertex through `v : S → V`; a
  directed configuration is a bijection from the out-half-edges to the in-half-edges. Eq. (35) is
  stated in exact form: the number of simple graphs is the number of configurations whose
  multigraph is simple divided by `∏_i k_i!` ([`equation35_simple`](../../Peixoto2012/HardConstraints/Configurations.lean#L379)), and that of multigraphs is
  `Ω^c` times the mean of `∏_{i<j} A_ij! ∏_i A_ii!!` ([`equation35_multigraph`](../../Peixoto2012/HardConstraints/Configurations.lean#L476)).
- **The heuristic of Sec. V.** By the maintainer's decision, the heuristic is defined
  ([`hardSimpleHeuristic`](../../Peixoto2012/HardConstraints/Heuristic.lean#L206), [`hardMultigraphHeuristic`](../../Peixoto2012/HardConstraints/Heuristic.lean#L310), [`hardDirectedHeuristic`](../../Peixoto2012/HardConstraints/Heuristic.lean#L392),
  [`hardDirectedMultigraphHeuristic`](../../Peixoto2012/HardConstraints/Heuristic.lean#L455)) as the paper computes it: Eq. (40) or (43), plus the leading
  terms of (48)–(49) (or (52), (56), (57)) for each vertex pair and each vertex, averaged over a
  binomial `k'_i` with `k_i` trials and probability `e_rs/e_r`. Eqs. (50), (53), (58), (59) are
  proved to be its value (with E10). The expansions (48), (49), (52), (56), (57) are proved for fixed
  degrees as the number of half-edges grows, with `=O[atTop]`.
- **The comparisons at `B = 1`.** "Becomes identical to the known expression" is read as: the
  formula at one block equals the logarithm of the source's asymptotic formula, with Stirling's
  form of the factorial in it ([`bc1978`](../../Peixoto2012/HardConstraints/Heuristic.lean#L269), [`wormald1981`](../../Peixoto2012/HardConstraints/Heuristic.lean#L369), [`bc1978_directed`](../../Peixoto2012/HardConstraints/Heuristic.lean#L491), [`bc1974`](../../Peixoto2012/HardConstraints/Heuristic.lean#L509)). The sources'
  formulas are taken as later works state them (Janson 2009 for simple graphs; Greenhill and McKay
  2013 for multigraphs and integer matrices); that they count the graphs asymptotically is not
  formalized.
- **The log-likelihood (60).** `logLikelihood A b L` is Eq. (60) for any matrix `A`; [`equation60`](../../Peixoto2012/Detection/LogLikelihood.lean#L147)
  derives it from Eq. (16) with refined blocks `(r, k)` of the degrees. Its first term is `2E` times
  a mutual information ([`first_term_mi`](../../Peixoto2012/Detection/LogLikelihood.lean#L394)).
- **The bias (64).** The block pairs at the ends of the edges are `N_s = E` independent samples of
  a distribution that charges every pair (E14); the plug-in mutual information is that of their
  empirical distribution, and the bias its mean minus the true one.
- **The sampler.** The states are the simple graphs with the given degrees ([`DegreeClass`](../../Peixoto2012/Detection/Sampler.lean#L35)); a
  proposal is an ordered pair of distinct edges with orientations, and a swap that would create a
  self-loop or a parallel edge is rejected ([`swapProposal`](../../Peixoto2012/Detection/Sampler.lean#L55)); the move is accepted with probability
  `min(1, p(G')/p(G))` for a positive target `p` ([`mhKernel`](../../Peixoto2012/Detection/Sampler.lean#L63)). "Ergodic" is read as: some power of
  the kernel has every entry positive ([`mh_ergodic`](../../Peixoto2012/Detection/Sampler.lean#L419)); "after equilibrium is reached" as the
  convergence of the `n`-step transition probabilities to `p/∑ p` ([`mh_converges`](../../Peixoto2012/Detection/Sampler.lean#L430)).
- **The cost of the greedy update.** The paper specifies no algorithm. The update is written in a
  step-counting monad ([`Costed`](../../Peixoto2012/Detection/Greedy.lean#L32)): one step for each arithmetic operation on the stored statistics
  `e_rs`, `e_r`, `n_r` and `∑_{i ∈ r} k_i^j` for `j ≤ L + 1`, read from the adjacency list of the
  moved vertex; [`greedyMove_cost`](../../Peixoto2012/Detection/Greedy.lean#L729) bounds the steps by `C · B (B (L + 1) + k_i)` with an absolute
  `C`, and [`greedyMove_spec`](../../Peixoto2012/Detection/Greedy.lean#L719) proves that the move maximizes Eq. (60) and that the statistics that
  Eq. (60) reads are updated.
- **Small claims.** "The fluctuations around the mean can be neglected" is Chebyshev's bound
  `(1 - w)/(δ² M w)` on the relative deviation of a binomial count ([`canonical_equiv`](../../Peixoto2012/Canonical.lean#L37)); "`⟨κ^l⟩ =
  O(⟨κ⟩^l)`" for Poisson expected degrees is the bound `C μ^l` for means `μ ≥ 1`
  ([`poisson_moment_le`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L671)); "inconsistent with the simple graph ensemble" is `κ ≤ N` under the
  constraints ([`kappa_le_size`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L164)); "the maximum of `L` increases monotonically with `B`" is "does not
  decrease" ([`L_monotone_B`](../../Peixoto2012/Detection/LogLikelihood.lean#L210)).
- **Conventions of arithmetic.** `Real.log 0 = 0` and division by zero is zero, so `0 ln 0 = 0`;
  `Real.binEntropy` is `H` in nats; subtraction in `ℕ` stops at `0`, so `(0 - 1)!! = 1` for an empty
  block, the paper's convention.

Corrected statements:

- Eq. (8): both counts, with self-loops (as printed) and without (E1).
- Eq. (22) inside a block and Eq. (43): as arXiv v5 and v4 print them (E2, E6).
- Eq. (25): the factor `1/2` before the last sum (E3).
- Eq. (29): `n_(r,κ)` for `n_(n,κ)` (E15).
- Eq. (49): `1/e_rr` for `1/e_rs` (E9).
- Eqs. (50), (53), (58): the heuristic value is the printed formula plus the term of the pairs
  `i = j` (E10).
- Eq. (60): `-2 S` plus a term of the degrees (E12).
- After Eq. (50): `⟨k'(k' - 1)⟩` for `⟨k'²⟩` (E15).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Eqs. (48), (49), (56), (57) ([`equation48`](../../Peixoto2012/HardConstraints/Expansions.lean#L418), [`equation49`](../../Peixoto2012/HardConstraints/Expansions.lean#L982), [`equation56`](../../Peixoto2012/HardConstraints/Expansions.lean#L1140), [`equation57`](../../Peixoto2012/HardConstraints/Expansions.lean#L1180)) | Stirling's approximation, printed as `ln x! ≈ (x - 1/2) ln x - x`, then an expansion in powers of `1/e` | the factorial ratios written as exact products of factors `1 + c/n + O(1/n²)` for fixed degrees, then the same expansion | the printed form is wrong, and a truncation of Stirling's series "up to logarithmic terms" does not control the stated errors | E8 |
| Eqs. (48), (56) inside a block ([`equation48_diag`](../../Peixoto2012/HardConstraints/Expansions.lean#L918), [`equation56_diag`](../../Peixoto2012/HardConstraints/Expansions.lean#L1162)) | the hypergeometric law (36) with `e_rr` | the law of the number of pairs in a uniform pairing ([`withinPairProb`](../../Peixoto2012/HardConstraints/Probabilities.lean#L514)), through its factorial moments and the Bonferroni inequalities | the law (36) is not the law of the number of edges between two vertices of one block | E7 |
| Eq. (19) ([`equation19`](../../Peixoto2012/SimpleGraphs/SoftDegree.lean#L769)) | `H` is "only defined for arguments in the range `0 ≤ x ≤ 1`" | the series `∑_l x^{l+1}/(l (l+1))` converges exactly when `x ≤ 1` | `Real.binEntropy` is defined on all of `ℝ`, so the paper's argument has no meaning in the formalization's representation | none |
| After Eq. (26) ([`multi_simple_same_entropy`](../../Peixoto2012/Multigraphs/Count.lean#L523)) | the entropies agree "since the probability of observing multiple edges vanishes" | the count of multigraphs that repeat no edge, compared with all of them, within `∑_rs e_rs²/(n_r n_s)` | the probability does not vanish at a fixed mean degree | E4 |

These departures are also recorded in the docstrings, in [`formalization.yaml`](../../palomar/Peixoto2012/formalization.yaml) and, where they
change a route, in [`route_differences.tsv`](route_differences.tsv). Every other proof follows the paper's derivation.

## 8. What each result depends on

The dependency table of [`scripts/Audit.lean`](../../scripts/Audit.lean) lists, for each result of the paper, the results from
prior work that its proof uses. Every row depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
[`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The rows that use prior work:

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Eq. (5) as a log-likelihood | [`bickel_chen`](../../Peixoto2012/Canonical.lean#L166) | [`External.BickelChen2009.profile`](../../Peixoto2012/External/BickelChen2009/Basic.lean#L90) |
| Eq. (35), both forms | [`equation35_simple`](../../Peixoto2012/HardConstraints/Configurations.lean#L379), [`equation35_multigraph`](../../Peixoto2012/HardConstraints/Configurations.lean#L476) | [`External.King2004.card_pairings_makes`](../../Peixoto2012/External/King2004/Basic.lean#L46) |
| Each simple graph comes from `∏_i k_i!` configurations; rejection samples uniformly | [`config_simple_fiber`](../../Peixoto2012/HardConstraints/Configurations.lean#L255), [`rejection_uniform`](../../Peixoto2012/HardConstraints/Configurations.lean#L274) | [`External.King2004.card_pairings_makes`](../../Peixoto2012/External/King2004/Basic.lean#L46) |
| `m!` fewer configurations for `m` parallel edges | [`king_mfact`](../../Peixoto2012/HardConstraints/Configurations.lean#L179) | [`External.King2004.card_pairings_makes`](../../Peixoto2012/External/King2004/Basic.lean#L46) |
| The sampler is ergodic and converges | [`mh_ergodic`](../../Peixoto2012/Detection/Sampler.lean#L419), [`mh_converges`](../../Peixoto2012/Detection/Sampler.lean#L430) | [`External.Taylor1981.switching_connected`](../../Peixoto2012/External/Taylor1981/Basic.lean#L315), [`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44) (lean4-markov-chains) |
| Eq. (64) | [`equation64`](../../Peixoto2012/Detection/Bias.lean#L32) | [`External.TrevesPanzeri1995.bias`](../../Peixoto2012/External/TrevesPanzeri1995/Basic.lean#L420) |
| Eq. (7) compared with Karrer and Newman | [`karrer_ndc`](../../Peixoto2012/KarrerNewman.lean#L50) | [`Karrer2011.equation6`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/StandardSBM.lean#L333) (lean4-karrer2011) |
| Eq. (18) compared with Karrer and Newman | [`karrer_dc`](../../Peixoto2012/KarrerNewman.lean#L73) | [`Karrer2011.equation23`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/DegreeCorrected.lean#L630), [`Karrer2011.equation12`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/StandardSBM.lean#L690) (lean4-karrer2011) |
| Eq. (60) at `L = 0` | [`L0_karrer_objectiveDC`](../../Peixoto2012/KarrerNewman.lean#L95) | [`Karrer2011.equation12`](https://github.com/formal-network-science/lean4-karrer2011/blob/a525c2bf418cea7998a950dcf9999d381061d699/Karrer2011/StandardSBM.lean#L690) (lean4-karrer2011) |

No other result uses a result from prior work; the audit counts only `External/` as prior work, and
the rows of Karrer and Newman come from the proofs. The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) finds
that every proof uses the results that the paper's derivation cites, except the differences
recorded in [`route_differences.tsv`](route_differences.tsv), each with its reason: results that the paper uses throughout
without citing them (Eq. (3), the number of pairings); comparisons of right-hand sides as
expressions, without the theorems that they equal the entropies; the heuristic values, defined
from the leading terms of the expansions, which are proved separately; counts made directly where
the paper reuses an undirected count; Eqs. (2) and (23), proved from the counts of the root library
of the collection, whose proofs count each class as Eqs. (1) and (22) do; and the departures of
Section 7.

## 9. Not formalized

- The empirical results of Sec. VI: the partitions inferred on the test ensembles (Figs. 2–7), the
  behaviour of the log-likelihood with `B` and `L`, the normalized mutual information found, and
  that the greedy algorithm "gets stuck" in local maxima and restarts often enough. The test
  ensembles (61), (62), (66) and the normalized mutual information (65) are definitions used only
  there.
- Claims about the literature: that the counting of graphs with a uniform degree sequence is an
  open problem (TeX 689–692, true of an intermediate range of degrees in 2012; Section 10), that
  the formula of Bender and Canfield is valid for `max k = o(√N)` (Janson), that the approximation
  (44) is "known to produce results which are compatible with more rigorous (and laborious)"
  calculations, and the content of [40] for multigraphs (E11). The comparisons at `B = 1` are
  formalized as identities of formulas (Section 6).
- Statements without precise content:
  - that the system (12)–(14) "admits no general closed-form solution";
  - that the ensemble of Eq. (10) "generalizes" Karrer and Newman's, and that Eq. (7) neglects
    "important contributions" in locally dense ensembles (its dropped term is bounded below by
    [`locally_dense`](../../Peixoto2012/SimpleGraphs/Standard.lean#L493));
  - that the condition `κ κ' ≪ e_r e_s/e_rs` is sufficient, and that (15) "can still be a bad
    approximation";
  - that the hard-constraint entropy (50) is "less complete" than (16);
  - that the sampler samples "the canonical ensemble" (footnote), beyond the target `p` of E13.

## 10. The paper in the literature

Searched on 2026-12-19: web search, the abstract pages on arXiv, the publishers and PubMed Central,
Crossref, zbMATH Open and Semantic Scholar records (its list of the papers citing this one), the
arXiv sources of the paper's versions, compared with each other, and GitHub for formalizations.
Google Scholar was not reachable, and several publishers refused automated access; the articles of
Bender and Canfield (1978), Bender (1974), Wormald (1981), Taylor (1981), Treves and Panzeri (1995)
and Miller (1955) were not read, and are described from their abstracts or from later works that
state their results. The works below are the closest to the paper's results; the description of
each is taken from the source.

### Before the paper

- The stochastic blockmodel: Holland, Laskey, Leinhardt, *Social Networks* 5 (1983),
  <https://doi.org/10.1016/0378-8733(83)90021-7>, with blocks given a priori.
- Entropies of network ensembles: Park, Newman, *Phys. Rev. E* 70, 066117 (2004),
  <https://doi.org/10.1103/PhysRevE.70.066117>, maximum-entropy ensembles in which simple graphs
  behave as fermions (`1/(e^Θ + 1)`) and multigraphs as bosons (`1/(e^Θ - 1)`), with the "classical
  limit" `e^{-Θ}` for sparse graphs, the terms the paper uses in Secs. III B and IV A. Bianconi,
  *EPL* 81, 28005 (2008), arXiv:0708.0153, and *Phys. Rev. E* 79, 036114 (2009), arXiv:0802.2888,
  and Bianconi, Pin, Marsili, *PNAS* 106, 11433 (2009), arXiv:0810.4412, compute entropies of
  ensembles with given degrees and given numbers of links between communities, by a saddle point,
  without closed counts. Bianconi (2009) derives the structural entropy of graphs with given
  degrees, `(⟨k⟩N)!!/∏ k_i! · exp(-(1/4)(⟨k²⟩/⟨k⟩)²)` up to `O(ln N)` in the exponent, from
  combinatorial arguments, and cites Bender and Canfield and McKay for a similar result when the
  largest degree is below `N^{1/3}`. Anand, Bianconi, *Phys. Rev. E* 82, 011116 (2010),
  arXiv:1001.4717, relate hard and soft constraints.
- Likelihoods of blockmodels: Bickel, Chen, *PNAS* 106, 21068 (2009),
  <https://doi.org/10.1073/pnas.0907096106>, the likelihood modularity, the canonical counterpart
  of Eq. (5) (Section 2); Karrer, Newman, *Phys. Rev. E* 83, 016107 (2011), arXiv:1008.3926, the
  sparse Poisson objectives with which Secs. III and VI compare (formalized in
  [lean4-karrer2011](https://github.com/formal-network-science/lean4-karrer2011), which this
  repository requires).
- Counting graphs with given degrees: Bender, Canfield, *J. Combin. Theory Ser. A* 24, 296–307 (1978),
  <https://doi.org/10.1016/0097-3165(78)90059-6>, the asymptotic number of graphs with bounded
  degrees, `exp(-λ - λ²)` times the count of configurations; Bollobás, *Europ. J. Combin.* 1 (1980),
  its proof by the configuration model; McKay (1985), the same formula for maximum degree
  `o(E^{1/4})`; McKay, Wormald, *Combinatorica* 11 (1991), the count for maximum degree
  `o(E^{1/3})`, with further terms in the exponent; McKay, Wormald, *Europ. J. Combin.* 11 (1990),
  the dense range, which the paper cites. Janson, *Combin. Probab. Comput.* 18, 205 (2009),
  arXiv:math/0609802, proves that the probability that the configuration model gives a simple
  graph is `exp(-Λ - Λ²) + o(1)` when the maximum degree is `o(N^{1/2})`, `N` the number of edges
  (its Corollary 1.4), the range the paper attributes to it. The paper does not cite McKay (1985)
  or McKay and Wormald (1991).
- The bias of information estimates: Miller (1955), in *Information theory in psychology II-B*, gave
  the `1/N` bias of the plug-in entropy, which Treves and Panzeri (1995) extend to the mutual
  information; the paper cites only the latter.
- The count of simple graphs with given block counts, Eqs. (1)–(2), was written before the paper:
  Rosvall, Bergstrom, *PNAS* 104, 7327 (2007), <https://doi.org/10.1073/pnas.0611034104>
  (arXiv:physics/0612035), Eq. (4), take its logarithm,
  `log [∏_i C(n_i (n_i - 1)/2, l_ii) ∏_{i>j} C(n_i n_j, l_ij)]`, as the description length of a
  network given its modules. The paper does not cite it; Peixoto (2013) does. No earlier source was
  found for the multigraph counts or the degree-corrected entropies.
- The correction of Sec. V for configurations with block structure was stated before the paper,
  heuristically: Söderberg, *Phys. Rev. E* 68, 015102(R) (2003), arXiv:cond-mat/0303466, colours the
  half-edges of a configuration model and states that the numbers of self-loops and of double edges
  behave asymptotically as independent Poisson variables, so that the probability of a simple graph
  is about `exp(-α - β)`; giving each half-edge the block of its vertex, `α` and `β` are the
  corrections of Eq. (50). The paper does not cite it.

### Concurrent work

No work with a first version within about a year of the paper's (27 December 2011) derives
entropies of blockmodel ensembles independently. Decelle, Krzakala, Moore, Zdeborová,
arXiv:1109.3041 (September 2011), *Phys. Rev. E* 84, 066106, give the phase diagram of the
detectability of the canonical blockmodel by the cavity method; Zhao, Levina, Zhu,
arXiv:1110.3854 (October 2011), *Ann. Statist.* 40, 2266 (2012), prove the consistency of
likelihood criteria under the degree-corrected blockmodel, which the paper cites for the
consistency of inferring the model; Yan et al., arXiv:1207.3994 (July 2012), *J. Stat. Mech.* (2014) P05007, show that
the likelihood ratio of the degree-corrected and standard blockmodels is not `χ²`-distributed in
sparse networks, which bears on corrections of the kind of Eq. (64). None of them cites the paper's
entropies or is cited for them.

### Since the paper

- Corrections: the paper's own arXiv v4 (29 September 2012) and v5 (11 November 2013) correct Eqs.
  (43) and (22) of the published article (E6, E2). No erratum is recorded by the publisher or in
  Crossref, and no later work was found that points out an error of the paper; the other findings
  of Section 3 are this audit's. Peixoto, *Phys. Rev. Lett.* 110, 148701 (2013), arXiv:1212.4794,
  notes that the sparse expressions overestimate the entropy of locally dense structures.
- Model selection: Peixoto (2013) uses the entropies (7) and (40) in a description length that
  chooses the number of blocks, a criterion that serves the purpose of the rule (64) (the PRL does
  not discuss that rule); Peixoto, *Phys. Rev. X* 4, 011047 (2014), arXiv:1310.4377, nests the
  blockmodels, and its Appendix C restates the entropies with the corrections of v4 and v5;
  Peixoto, *Phys. Rev. E* 95, 012317 (2017), arXiv:1610.02703, gives the exact microcanonical
  likelihoods of the degree-corrected blockmodel as counts of configurations, recalls that the
  microcanonical and canonical ensembles are not equivalent (citing this paper among others), and
  shows that with suitable priors the marginal likelihood is exactly equivalent to the
  microcanonical model. For the number of blocks, Wang, Bickel, *Ann. Statist.* 45, 500 (2017),
  give the limiting law of the log-likelihood ratio under under- and over-fitting, and Ma, Su,
  Zhang, *J. Mach. Learn. Res.* 22 (2021), treat the degree-corrected model when the mean degree
  grows at least like `log n`.
- Counting graphs with given degrees: Liebenau, Wormald, *J. Eur. Math. Soc.* 26 (2024),
  arXiv:1702.08373, prove the formula of McKay and Wormald for regular and near-regular degree
  sequences at every density, the case the paper calls open (TeX 689–692); their arXiv:2006.15797,
  *Random Structures Algorithms* 62 (2023), count bipartite graphs and loopless directed graphs by
  degrees. Greenhill, McKay, *SIAM J. Discrete Math.* 27, 2064 (2013), arXiv:1303.4218, count sparse
  multigraphs with given degrees and restrictions on loops and multiplicities, the rigorous
  counterpart of the corrections of Sec. V C; McKay, Greenhill, *Linear Algebra Appl.* 436 (2012),
  arXiv:1103.0080, count graphs with loops of weight one or two. Gao, Wormald, *Adv. Math.* 287,
  412 (2016), arXiv:1404.1250, count graphs with heavy-tailed degree sequences. Kawamoto, *J. Phys.
  Complexity* 4, 035005 (2023), arXiv:2305.10996, estimates the entropy of graphs with given degrees
  at finite size and cites the paper.
- Counts with both degrees and blocks: no asymptotic enumeration was found. Casiraghi, *Appl.
  Netw. Sci.* 4, 123 (2019), arXiv:1811.05337, gives a hypergeometric model with block constraints;
  Erdős, Hartke, van Iersel, Miklós, *Electron. J. Combin.* 24 (2017) P2.47, study which degree
  sequences with given block edge counts are realizable; Czabarka, Dutle, Erdős, Miklós, *Discrete
  Appl. Math.* 181 (2015), arXiv:1302.3548, prove that the realizations of a joint degree matrix are
  connected by restricted swaps.
- Equivalence of ensembles: Squartini, de Mol, den Hollander, Garlaschelli, *Phys. Rev. Lett.* 115,
  268701 (2015), arXiv:1501.00388, prove that ensembles with hard and soft degree constraints are not
  equivalent when the number of constraints grows like `N`; Garlaschelli, den Hollander, Roccaverde,
  *J. Phys. A* 50, 015001 (2017), arXiv:1603.08759, extend this to constraints with block and
  community structure, and expect, without a proof, the same for the degree-corrected block model
  with large degrees, against the paper's claim of equivalence (E5).
- Poisson limits with block structure: Bordenave, Caputo, *Probab. Theory Related Fields* (2015),
  arXiv:1308.5725, Theorem 4.5, prove that the numbers of short cycles, self-loops and double edges
  included, of a configuration model whose half-edges carry finitely many colours, each vertex with a
  bounded number of half-edges of each colour, converge to independent Poisson variables: a
  rigorous form, with fixed blocks and given degrees towards each block, of the assumption behind
  Sec. V.

### Formalizations

- No formalization of the paper was found, in Lean or other systems; Mathlib has the binary entropy
  and Stirling's formula but no blockmodel.
- Lean formalizations of results the paper cites, found in the search and not consulted:
  - google-deepmind/formal-papers (`PaperLib/Probability/Combinatorics/ConfigurationModel`,
    created December 2026, described by its README as AI-generated) states the number of pairings,
    that each simple graph comes from `∏ d_v!` pairings, that conditioning on simplicity gives the
    uniform law, and a bound on `|ln P(simple) + λ + λ²|` for small maximum degree, the result of
    Bender and Canfield with which Eq. (50) is compared. Its README says that some well-known
    theorems are stated there as axioms; whether these results depend on them was not checked.
  - openai/math (statements in `lean/ComparatorChallenges/SwitchChain.lean`, proofs under
    `lean/OAI/Probability/SwitchChain/`, October 2026, described by its README as produced by a
    model) proves that the switch chain on the simple realizations of a graphical degree sequence
    is connected, with a polynomial mixing time, the result this formalization proves as
    [`External.Taylor1981.switching_connected`](../../Peixoto2012/External/Taylor1981/Basic.lean#L315).
  - facebookresearch/atlas-lean (`library/MathlibExt/Probability/Networks/RandomGraph.lean`)
    defines a blockmodel's law with latent labels and proves its invariance under relabelling,
    without entropies or counts.
- In Isabelle, the Archive of Formal Proofs has thresholds of random graphs (Hupel, 2014) and
  nothing on blockmodels or the configuration model.

## 11. What's next

### Open directions

- **The hard ensembles.** The paper's Eqs. (50), (53), (58), (59) rest on an independence
  assumption that it calls not rigorous; the formalization proves them as the value of that
  heuristic. Whether `ln Ω` for simple graphs with given degrees and block counts equals Eq. (50)
  plus `o(1)` in a sparse regime is open as far as this audit found (Section 10). With the blocks
  fixed and the expected numbers of self-loops and double edges bounded, the method of moments that
  proves the case of one block, with the exact means of the configuration model in place of the
  paper's binomial `k'_i` (the numbers `k'_i` are hypergeometric, and the two differ at relative
  order `1/e_rs`), is expected to give it, as Bordenave and Caputo's theorem suggests; growing means
  are not covered by that method; at `B = 1` it is
  the theorem of Bender and Canfield and of McKay and Wormald, and Greenhill and McKay (2013) give
  the multigraph count of Eq. (58). When the degree of each vertex into each block is given, the
  count factorizes into counts of bipartite graphs and of graphs with given degrees, which have
  known asymptotics; the difficulty is the sum over these refined degrees. A proof would need a switching or a
  Poisson-approximation argument for configurations with block structure, controlling the joint
  law of the numbers of loops and of double edges inside and between blocks.
- **The bias of the log-likelihood.** For undirected networks the bias of the first term of Eq.
  (60) at a fixed partition is not `(B - 1)²` (E14). A test of the number of blocks needs the law of
  the maximized likelihood over partitions: Wang and Bickel (2017) and Ma, Su and Zhang (2021) give
  it when the mean degree grows (Section 10). With a bounded mean degree, the regime of the paper's
  examples, it is open as far as this audit found.
- **The classical limit.** The paper does not bound the distance between (15) and the solution of
  (12)–(14). A bound in terms of `max κ κ' e_rs/(e_r e_s)` would make Eqs. (16) and (33)
  quantitative.

### Simpler proofs

- The exactness of Eq. (16) for blocks of vertices of one degree (Sec. VI B): each term of Eq.
  (10) at the block counts, expanded with Eq. (4) and `e_r = κ_r n_r`, is the corresponding term of
  (16), without the refined blocks of Eqs. (15)–(16). Checked in Lean: [`degree_blocks_exact_direct`](../../Peixoto2012/Detection/LogLikelihood.lean#L316)
  beside [`degree_blocks_exact`](../../Peixoto2012/Detection/LogLikelihood.lean#L238), which follows the paper.
- Stirling's approximation of the binomial coefficient: the largest term of the binomial expansion
  gives `N H(m/N) - ln (N + 1) ≤ ln C(N, m) ≤ N H(m/N)` for every `N` and `m`, with no asymptotics
  of factorials. Checked in Lean ([`stirling_binom`](../../Peixoto2012/SimpleGraphs/Standard.lean#L71)).
- The expansions of Sec. V for fixed degrees: the factorial ratios are finite products, so the
  expansions in `1/e` need no Stirling formula (E8). Checked in Lean.
- The counts (37)–(39) are one count of pairings by class pairs, `∏_r e_r!/∏_s e_rs! · ∏_{r<s} e_rs!
  · ∏_r (e_rr - 1)!!`, which also gives King's count of the configurations of a multigraph.
  Checked in Lean ([`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/f30a273e667a811c7f18eae034a322fc6eee9eca/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L543)).

### The formalization

- [`Peixoto2012/Basic/`](../../Peixoto2012/Basic) holds general mathematics that Mathlib lacks: the series and bounds of
  the binary entropy and of `ln C(M, m)` (`Analysis/SpecialFunctions/BinaryEntropy`), stated for
  Mathlib, with no reference to blockmodels, a candidate for Mathlib. The counts of subsets and
  multisets by class and of pairings with given class-pair counts are in the root library of the
  collection, `NetworkScience.ForMathlib.Combinatorics`.
- The exact counts of Secs. III–V are in the root library of the collection,
  `NetworkScience.Count`, formalized from this paper for the other formalizations of the collection
  that count graphs with given block counts; this library proves Eqs. (2), (8), (23) and (27) from
  them.
- [`Peixoto2012/External/`](../../Peixoto2012/External) holds the cited results of Section 2, reusable by any formalization that
  cites them: Bickel and Chen's likelihood modularity, King's count, Treves and Panzeri's bias, and
  the connectivity of degree classes under switchings.
- The comparisons at `B = 1` are identities of formulas. A Lean proof of Bender and Canfield's
  asymptotic, such as the one in google-deepmind/formal-papers (Section 10), would turn the
  comparison of Eq. (50) into a statement about the number of graphs, once it can be required on
  this repository's Mathlib.
- The sources of King, Taylor and Treves and Panzeri were not read (Section 2). Their arguments, if
  read, could replace the formalization's own where they differ.
