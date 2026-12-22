# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, placed it
  first in lean4-sbm with the other papers on the stochastic block model and then in a repository
  of its own, and decided:
  - to formalize the entropies with hard degree constraints (Sec. V) as the value of the paper's
    heuristic, with its exact ingredients and expansions proved;
  - to state Eq. (8) both as printed and without self-loops;
  - to prove every cited result, the bias of the mutual information and the connectivity of degree
    classes under switchings included, and to give the greedy update an explicit cost model;
  - to merge the counts into lean4-sbm's main branch early, for the other papers of the
    repository.
- Formalization: Claude Code 2.1.353, in the VS Code extension, with the model Claude Opus 5.5
  (`claude-opus-5-5`) for the main session and for the sub-agents, in one session; two calls of
  the sub-agents went to Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus
  5.5) checked the statements against the TeX source, compared the proofs with the paper's
  derivations, and checked the report's findings (recomputed by script or by enumeration) and its
  account of the literature against the TeX source, the published article and the sources.
- The count of pairings by class pairs, written for this paper, is in the root library of the
  collection, `NetworkScience`; the session that maintains the collection moved it there. The
  counts of graphs with given block counts, written for this paper, are in the library of the block
  model papers (`NetSciSbm.Count`).

## First formalization (2026-12-19)

How it was made:

- The main session read the paper's TeX source (arXiv 1112.6028v5) and the published text, wrote
  the inventory of its claims, and asked the maintainer the questions above. A sub-agent searched
  the cited sources.
- The main session wrote the statements of every claim and the Challenge. Two independent
  sub-agents checked them against the TeX source, one for Secs. II–IV and one for Secs. V–VI;
  their findings were applied before the baseline commit of the statements.
- Fourteen sub-agents, most of them at once, proved the library in parallel, one per part: the
  general lemmas of the binary entropy and of counts by class, the exact counts, the entropies, the
  Lagrange conditions, the soft ensembles, the laws of Sec. V, the expansions, the configurations,
  the count of pairings with King's count, the heuristic, Bickel and Chen's likelihood with the
  canonical ensemble and the log-likelihood, the sampler with the switching theorem, the bias with
  Treves and Panzeri's expansion, and the greedy update. The main session integrated their work,
  corrected two statements of its own that were false (the greedy update's specification and the
  strict comparison of the footnote to Eq. (15), with counterexamples), and ran the audit of the
  axioms, the route check and Comparator.
- The main session cleaned up the unused hypotheses and instances. Two independent sub-agents
  compared the proofs with the paper's derivations; the routes of Eq. (16) for blocks of one degree
  and of King's count were changed to follow the paper.
- A sub-agent searched the literature and the paper's versions; an independent sub-agent checked
  the findings, recomputing every number, and then the account of the literature and of what comes
  next. The main session wrote the documents, applied the corrections, and proved the comparisons
  with Karrer and Newman on their formalization once it was merged.

Figures, from the start, 2026-12-19 16:19 (UTC−08:00), to the commit that completes
[`REPORT.md`](REPORT.md), 2026-12-19 19:40 (UTC−08:00), from the session transcript:

- elapsed time: 3.36 h;
- sub-agents: 28, at most 14 running at once, 7.3 h of work in all;
- sub-agents: 1,535 tool calls; tokens: 2.58M output, 5.71M input, 209M cache reads;
- main session: 408 tool calls; tokens: 0.69M output, 1.39M input, 216M cache reads;
- model calls: `claude-opus-5-5`, 402 by the main session and 1,406 by the sub-agents;
  `claude-haiku-5-5`, 2 by a sub-agent.

The figures leave out the work of the other sessions of the repository and of the collection, among
them the formalization of Karrer and Newman and the move of the count of pairings to the root
library.

## The repository of its own (2026-12-19)

The maintainer decided that each paper of the collection has a repository of its own, and that the
counts of graphs with given block counts, which other papers need, go to the root library.

How it was made:

- The main session wrote the counts of simple graphs, multigraphs, digraphs, directed multigraphs
  and configurations with given block counts for the root library, `NetworkScience.Count`, stated
  for its multigraphs, simple graphs and digraphs, with the counts of subsets and multisets by
  class; the session that maintains the collection reviewed them and released NetworkScience 0.3.0.
- The main session created this repository from the collection's templates, moved the library,
  its cited results, the Palomar files and the documents into it, proved Eqs. (2), (8), (23) and
  (27) from the root library's counts through bridges of the block counts and block sizes, required
  lean4-karrer2011 for the comparisons with Karrer and Newman, and ran the build, the audit, the
  route check, Comparator and Palomar's local checks. No statement of the paper's results changed.

Figures, from 2026-12-19 19:41 (UTC−08:00) to 20:50 (UTC−08:00), of the main session, from the
session transcript; the sub-agents of that time worked on matters outside this repository:

- elapsed time: 1.15 h;
- main session: 120 tool calls; tokens: 0.14M output, 0.25M input, 74M cache reads;
- model calls: `claude-opus-5-5`, 121 by the main session.

## The convergence of the sampler from lean4-markov-chains (2026-12-21)

The first formalization proved the convergence of a primitive finite chain, and the primitivity of
an irreducible chain with closed walks of lengths 2 and 3, inside the module of the sampler. Once
the maintainer's package [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains)
proved both in general, the session that coordinates the collection's papers on the stochastic block
model (Claude Code with Claude Opus 5.6, `claude-opus-5-6`) replaced these proofs by the package's
theorems. The statements of the paper's results did not change.

## The library of the block model papers (2026-12-21)

The counts of graphs with given block counts moved from the root library to
[lean4-netsci-sbm](https://github.com/formal-network-science/lean4-netsci-sbm), the library of the
papers on the stochastic block model, which also holds Stirling's bounds of `ln n!` that several of
these papers had proved separately. The same session made this library require it. The statements of
the paper's results did not change.
