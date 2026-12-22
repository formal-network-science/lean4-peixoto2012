# Peixoto 2012, in Lean

A Lean 4 formalization of Tiago P. Peixoto (2012), "Entropy of stochastic blockmodel ensembles",
Physical Review E 85, 056122, <https://doi.org/10.1103/PhysRevE.85.056122> (arXiv:1112.6028). It
belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper counts the networks of a stochastic blockmodel: the simple graphs and the multigraphs,
directed or not, with given numbers of edges `e_rs` between blocks, with or without degree
constraints. Their logarithms are the entropies of the ensembles. The paper expands them for large
and sparse networks and turns them into a log-likelihood for detecting blocks, with corrections for
broad degree distributions. With hard degree constraints it computes the entropies through
configurations of half-edges and an assumption that it calls not rigorous.

Every mathematical claim of the paper is formalized and proved:
- the exact counts;
- the entropies, with explicit bounds on the errors of Stirling's approximation and of the sparse
  limits;
- the maximum entropy of the soft ensembles;
- the counts and probabilities of configurations, and the expansions of Sec. V;
- the log-likelihood, its sampler, its greedy update and its bias.

By the maintainer's decision, the entropies with hard degree constraints, Eqs. (50), (53), (58) and
(59), are proved to be the value of the paper's heuristic. Nothing claims that the heuristic
approximates the number of graphs. The results on data are not formalized ([`REPORT.md`](docs/Peixoto2012/REPORT.md),
Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Sec. II: canonical and microcanonical ensembles | proved |
| Sec. III A: simple graphs, Eqs. (1)–(9) | proved; Eq. (8) both as printed and without self-loops (E1) |
| Sec. III B: soft degree constraints, Eqs. (10)–(21) | proved |
| Sec. IV: multigraphs, Eqs. (22)–(34) | proved; Eqs. (22), (25) corrected (E2, E3) |
| Sec. V A: configurations, Eqs. (35)–(43) | proved; Eq. (43) corrected (E6) |
| Sec. V B, V C: hard degree constraints, Eqs. (44)–(59) | the exact laws and counts proved; the expansions proved for fixed degrees (Eq. (49) corrected, E9); Eqs. (50), (53), (58), (59) proved as the value of the paper's heuristic |
| Sec. VI: detection, Eqs. (60)–(66) | proved; Eq. (60) as `-2 S` (E12); Eq. (64) for `E` samples (E14); the results on data not formalized |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Peixoto2012/Challenge.lean`](palomar/Peixoto2012/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Eqs. (1)–(2) ★ | [`equation2`](Peixoto2012/SimpleGraphs/Count.lean#L193) | the number of simple graphs with block counts `e` is `∏_{r>s} C(n_r n_s, e_rs) ∏_r C(C(n_r, 2), e_rr/2)` |
| Eq. (8) ★ | [`equation8`](Peixoto2012/SimpleGraphs/Count.lean#L206), [`equation8_loopless`](Peixoto2012/SimpleGraphs/Count.lean#L217) | directed graphs: `∏_rs C(n_r n_s, e_rs)` with self-loops allowed, `C(n_r (n_r - 1), e_rr)` on the diagonal without them |
| Eqs. (22)–(23), (27) ★ | [`equation23`](Peixoto2012/Multigraphs/Count.lean#L406), [`equation27`](Peixoto2012/Multigraphs/Count.lean#L417) | the numbers of multigraphs, with `((N, m)) = C(N + m - 1, m)` |
| Eq. (5) ★ | [`equation5`](Peixoto2012/SimpleGraphs/Standard.lean#L371) | `S_g = ln Ω` is `(1/2) ∑_rs n_r n_s H(e_rs/(n_r n_s))` within explicit bounds |
| Eq. (24) ★ | [`equation24`](Peixoto2012/Multigraphs/Standard.lean#L210) | the same for multigraphs, `(1/2) ∑_rs (n_r n_s + e_rs) H(n_r n_s/(n_r n_s + e_rs))` |
| Eqs. (7), (26) | [`equation7`](Peixoto2012/SimpleGraphs/Standard.lean#L477), [`equation26`](Peixoto2012/Multigraphs/Standard.lean#L341) | the sparse limits, with the dropped terms bounded by `∑_rs e_rs²/(n_r n_s)` |
| Eqs. (12)–(14) ★ | [`equation12`](Peixoto2012/SimpleGraphs/SoftMaximum.lean#L101) | a maximum of the soft degree-corrected entropy solves the Fermi system for some Lagrange multipliers |
| Eqs. (15), (16) ★ | [`equation15`](Peixoto2012/SimpleGraphs/SoftDegree.lean#L240), [`equation16`](Peixoto2012/SimpleGraphs/SoftDegree.lean#L509) | the classical limit satisfies the constraints exactly, and there the entropy is Eq. (16) |
| Eqs. (37)–(39) ★ | [`equation39`](Peixoto2012/HardConstraints/Configurations.lean#L158) | the number of configurations with block counts `e` is `∏_r (e_r!/∏_s e_rs!) ∏_{r<s} e_rs! ∏_r (e_rr - 1)!!` |
| Eq. (35) | [`equation35_simple`](Peixoto2012/HardConstraints/Configurations.lean#L380), [`equation35_multigraph`](Peixoto2012/HardConstraints/Configurations.lean#L477) | the numbers of graphs are the numbers of configurations times the exact corrections `Ξ` |
| Eqs. (36), (47) | [`equation36`](Peixoto2012/HardConstraints/Probabilities.lean#L123), [`equation47`](Peixoto2012/HardConstraints/Probabilities.lean#L461) | the probabilities of `m` parallel edges and of no self-loop in a random configuration |
| Eqs. (50), (53), (58), (59) | [`equation50`](Peixoto2012/HardConstraints/Heuristic.lean#L227), [`equation53`](Peixoto2012/HardConstraints/Heuristic.lean#L414), [`equation58`](Peixoto2012/HardConstraints/Heuristic.lean#L331), [`equation59`](Peixoto2012/HardConstraints/Heuristic.lean#L472) | the value of the heuristic of Sec. V |
| Eq. (60) | [`equation60`](Peixoto2012/Detection/LogLikelihood.lean#L147), [`L0_karrer_objectiveDC`](Peixoto2012/KarrerNewman.lean#L95) | the log-likelihood is `-2 S` of Eq. (16) plus a term of the degrees; at `L = 0` it is Karrer and Newman's objective |
| Sec. VI A | [`mh_detailed_balance`](Peixoto2012/Detection/Sampler.lean#L308), [`mh_ergodic`](Peixoto2012/Detection/Sampler.lean#L419), [`mh_converges`](Peixoto2012/Detection/Sampler.lean#L430) | the edge-swap sampler is reversible, ergodic and converges to its target |
| Eq. (64) | [`equation64`](Peixoto2012/Detection/Bias.lean#L32) | the bias of `2E` times the plug-in mutual information of `E` samples is `(B - 1)² + O(1/E)` |

The claims in running text are listed with their labels in [`paper_routes.tsv`](docs/Peixoto2012/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E1 | Eq. (8) gives `C(n_r², e_rr)` inside a block for directed simple graphs, which counts self-loops; without them it is `C(n_r (n_r - 1), e_rr)` |
| E2, E6 | The published Eqs. (22) and (43) have `n_r²/2` places inside a block for multigraph edges, for `n_r (n_r + 1)/2`, and `e_r e_s` for `e_r⁺ e_s⁻`; arXiv v5 and v4 correct both without comment |
| E3 | Eq. (25) lacks the factor `1/2` of its last sum |
| E14 | Eq. (64) does not state the number of samples, and for an undirected network whose edges have independent ends the bias is `B (B - 1)/2`, not `(B - 1)²` |
| E8 | Stirling's approximation is printed as `ln x! ≈ (x - 1/2) ln x - x`, the form of `ln (x - 1)!`; the expansions it is used for are right |
| E7 | Inside a block the paper applies the hypergeometric law (36), where the half-edges are paired among themselves; the leading term is the same |
| E4 | "The probability of observing multiple edges vanishes" is false at a fixed mean degree; the entropies still agree to the order of the dropped term |
| E5 | The difference between the ensembles with hard and soft degree constraints grows with the degrees, about `(1/2) ln (2π k)` per vertex, rather than disappearing as the paper says; Garlaschelli, den Hollander and Roccaverde (2017) expect the same |
| E11 | Reference [40] is an article on Boolean functions; the comparisons with Bender and Canfield are unsupported for directed graphs and could not be confirmed for multigraphs |
| E13 | The target of the sampler is written as a sum of edge weights, which cannot give the sampled block structure; the acceptance rule is right |

The full list is in [`REPORT.md`](docs/Peixoto2012/REPORT.md), Section 3. The proofs follow the paper's derivations,
except at steps that are wrong or have no meaning in Lean, listed with their reasons in
[`REPORT.md`](docs/Peixoto2012/REPORT.md), Section 7.

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's derivation
  cites; the differences, with their reasons, are in [`route_differences.tsv`](docs/Peixoto2012/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against
  the TeX source and the sources by AI agents independent of their writers. No person has reviewed
  the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | the binary entropy, Stirling's formula, combinatorics of finite types, permutations |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`) | the multigraphs and their block counts, and the counts of pairings of half-edges by class pairs, from which Eq. (39) is proved |
| [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (`NetSciCommunityDetection`) | the library of the hub, which every paper of the hub requires |
| [lean4-netsci-sbm](https://github.com/formal-network-science/lean4-netsci-sbm) (`NetSciSbm`) | the numbers of graphs with given block counts (`NetSciSbm.Count`, formalized from this paper), from which Eqs. (2), (8), (23) and (27) are proved, and Stirling's bounds of `ln n!` |
| [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (`MarkovChains`) | the convergence of a primitive finite chain to its stationary law, and the criterion of primitivity by the lengths of circuits, for the sampler of Sec. VI A |
| [lean4-karrer2011](https://github.com/formal-network-science/lean4-karrer2011) (`Karrer2011`) | Karrer and Newman's log-likelihoods, with which Secs. III and VI compare |

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Peixoto2012/`](palomar/Peixoto2012): [`Challenge.lean`](palomar/Peixoto2012/Challenge.lean),
[`Solution.lean`](palomar/Peixoto2012/Solution.lean), [`comparator.json`](palomar/Peixoto2012/comparator.json) and [`formalization.yaml`](palomar/Peixoto2012/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Peixoto2012/comparator.json
```

## Layout

| Path | Contents |
| --- | --- |
| [`Peixoto2012/`](Peixoto2012) | the paper's library: `Defs` (the definitions of the Challenge), `SimpleGraphs/`, `Multigraphs/`, `HardConstraints/`, `Canonical`, `Detection/`, `KarrerNewman` |
| [`Peixoto2012/Basic/`](Peixoto2012/Basic) | general mathematics: the series and bounds of the binary entropy |
| [`Peixoto2012/External/`](Peixoto2012/External) | the cited results: Bickel and Chen, King, Taylor, Treves and Panzeri |
| [`palomar/Peixoto2012/`](palomar/Peixoto2012) | the Palomar submission |
| [`docs/Peixoto2012/`](docs/Peixoto2012) | the report, the credits, the routes |

## Related work and credits

- The paper in the literature: [`REPORT.md`](docs/Peixoto2012/REPORT.md), Section 10.
- Written by Claude Code (Claude Opus 5.5) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Peixoto2012/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
