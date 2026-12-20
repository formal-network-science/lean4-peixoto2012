# Treves and Panzeri (1995)

A. Treves and S. Panzeri, "The upward bias in measures of information derived from limited data
samples", *Neural Computation* 7, 399–407 (1995), <https://doi.org/10.1162/neco.1995.7.2.399>.

## The statement

The mutual information of the empirical distribution of `N` independent samples of a pair
`(x, y)` overestimates that of the distribution by `(X − 1)(Y − 1) / (2N) + O(1/N²)` nats, `X` and
`Y` being the numbers of values of `x` and `y`. Lean: `External.TrevesPanzeri1995.bias`, for a
distribution charging every pair of values, with the samples drawn independently (multinomial
counts).

The 1995 article was not readable here (publisher's paywall). The statement is checked against the
authors' restatement of it in S. Panzeri and A. Treves, "Analytical estimates of limited sampling
biases in different information measures", *Network: Computation in Neural Systems* 7, 87–107
(1996), Eqs. (5)–(7): for stimuli drawn at random (multinomial sampling) and every response bin of
nonzero probability for every stimulus, the first term of the bias is
`(S − 1)(R − 1) / (2N ln 2)` bits, that is `(S − 1)(R − 1) / (2N)` nats.

Peixoto (2012) states the bias under the assumption that "the fluctuations of the counts in each
bin of the distribution are independent"; the statement here takes the samples independent, so
that the counts are multinomial, the setting of the authors' restatement. The first-order term is
the same.

## How the papers use it

Peixoto (2012), Eq. (64): the first term of its log-likelihood (60) is `2E` times a mutual
information, so that its upward bias, with the `E` edges as the samples, is `(B − 1)²`.

## The argument

The expansion of the plug-in entropy (Miller 1955, Harris 1975). The plug-in mutual information is
`Ĥ(x) + Ĥ(y) − Ĥ(x, y)`, each plug-in entropy a sum over cells of `−P̂ ln P̂` with `P̂` a binomial
proportion. Taylor's expansion of `t ln t` at the cell probability `q` to third order, with a
remainder at most `4 (t − q)⁴ / q³` for every `t ≥ 0`, and the exact central moments of a binomial
proportion up to the fourth give `E[−P̂ ln P̂] = −q ln q − (1 − q)/(2N) + O(1/N²)`; summing over
the cells of the pairs and of the two marginals gives the bias.
