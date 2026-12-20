# Taylor (1981)

R. Taylor, "Constrained switchings in graphs", in *Combinatorial Mathematics VIII* (K. L.
McAvaney, ed.), Lecture Notes in Mathematics 884, Springer, 1981, pp. 314–336.

## The statement

Any two simple graphs on the same vertices with the same degrees are joined by a sequence of
switchings, a switching replacing two edges `uv`, `xy` on four distinct vertices by `uy`, `xv`.
Lean: `External.Taylor1981.switching_connected`.

Taylor's chapter was not readable here (publisher's paywall). Secondary sources report that Taylor
proved more: the connected realizations are connected by switchings among themselves. The
statement here is the classical one that Peixoto's use needs, as J. Bereg and H. Ito state it
("Transforming graphs with the same graphic sequence", *Journal of Information Processing* 25,
2017, Theorem 4): two simple graphs on the same vertices have the same degrees exactly when a
sequence of 2-switches transforms one into the other. It goes back to Petersen (1891) and
Hakimi (1962).

## How the papers use it

Peixoto (2012), Sec. VI A: the chain that samples its test networks, which swaps the end points of
two edges, is ergodic (`Peixoto2012.mh_ergodic`).

## The argument

The formalization's own exchange argument, by induction on the number of edges of `G` that are not
edges of `H`: at a vertex of largest such degree one switching, in `G` or in `H`, removes two of
them and adds at most one. It is not Taylor's argument, whose chapter was not read.
