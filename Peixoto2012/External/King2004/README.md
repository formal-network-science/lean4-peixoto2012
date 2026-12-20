# King (2004)

O. D. King, "Comment on 'Subgraphs in random networks'", *Physical Review E* 70, 058101 (2004),
<https://doi.org/10.1103/PhysRevE.70.058101>.

## The statement

In the configuration model, a multigraph with `w_ij` edges between the vertices `i ≠ j` and
`w_ii` self-loops at `i` is made by `∏_i k_i! / (∏_{i < j} w_ij! ∏_i w_ii! 2^{w_ii})` of the
pairings of the half-edges, so that multigraphs are not equally likely.
Lean: `External.King2004.card_pairings_makes`.

The article was not readable here (publisher's paywall). The statement is the one Peixoto
attributes to it and to Newman's textbook (Sec. V C), and it is checked against the formula of
B. K. Fosdick, D. B. Larremore, J. Nishimura and J. Ugander, "Configuring random graph models with
fixed degree sequences", *SIAM Review* 60, 315–355 (2018), Sec. 4, Eqs. (1)–(4).

## How the papers use it

Peixoto (2012), Sec. V C (`Peixoto2012.king_mfact`, Eq. (35) for multigraphs): the correction
`Ξ` of the number of configurations, with `A_ii = 2 w_ii` and `w_ii! 2^{w_ii} = A_ii!!`.

## The argument

From the count of pairings by class pairs (`Equiv.Perm.card_isPairing_classPairCount_mul`, in the
root library's `NetworkScience/ForMathlib/Combinatorics/Pairing.lean`) with the vertex of each
half-edge as its class: the class-pair counts of a pairing are the multigraph's matrix `A`
(`A_ij = w_ij`, `A_ii = 2 w_ii`), and `A_ii!! = (2 w_ii)!! = 2^{w_ii} w_ii!`.
