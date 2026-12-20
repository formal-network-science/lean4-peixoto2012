# Bickel and Chen (2009)

P. J. Bickel and A. Chen, "A nonparametric view of network models and Newman–Girvan and other
modularities", *Proceedings of the National Academy of Sciences* 106, 21068–21073 (2009),
<https://doi.org/10.1073/pnas.0907096106>.

## The statement

Section "Newman–Girvan and Likelihood Modularities": for a fixed assignment of the nodes to
communities, with `O_ab` the block sums of the adjacency matrix and `n_ab = n_a n_b` for `a ≠ b`,
`n_aa = n_a (n_a − 1)`, the conditional log-likelihood of the adjacency matrix is
`(1/2) ∑_ab (O_ab log P_ab + (n_ab − O_ab) log (1 − P_ab))`, and maximizing it over `P` gives the
likelihood modularity `Q_LM = (1/2) ∑_ab n_ab τ(O_ab / n_ab)`, with
`τ(x) = x log x + (1 − x) log (1 − x)`. Lean: `External.BickelChen2009.profile`.

## How the papers use it

Peixoto (2012) says, after its Eq. (5), that Eq. (5) "has been derived by other means" by Bickel
and Chen, "expressed as a log-likelihood function, for the canonical variant of the ensemble":
`Q_LM` is minus the sum of `N_rs H(m_rs / N_rs)` over the block pairs, the exact form of which
Eq. (5) is the large-block approximation (`Peixoto2012.bickel_chen`).

## The argument

The profile of a Bernoulli log-likelihood: by Gibbs' inequality (`ln t ≤ t − 1`),
`m log p + (N − m) log (1 − p) ≤ N τ(m / N)` for `p ∈ (0, 1)`, with equality at `p = m / N`; the
block model's log-likelihood is a sum of such terms, one for each pair of blocks.
