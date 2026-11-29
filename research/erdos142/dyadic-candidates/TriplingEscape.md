# Tripling differences on a four-term curvature board

Let B be an open subset of the m-dimensional torus, with a locally integrable energy f satisfying the four-term curvature inequality with c>0 and a positive integer multiplier M. Let K be a compact subset of B. For a centre a, let Pₜ(a,K) be the Haar probability that the 2(t+1) sites a±3ʲd, 0≤j≤t, all lie in K, for a single uniform random difference d. Uniformly over the choice of centre,
$$
P_t(a,K)\le C_K(1+t)^{L_K}\,3^{-mt}.
$$
If K contains a ball around a then $P_t(a,K)\ge c_{K,a}3^{-mt}$. Thus the exponential rate of escape is exactly $m\log3$ at such a centre. Every difference whose entire infinite orbit stays in the compact set satisfies $2M3^j d=0$ in the torus for some integer j. The conclusions apply to any number of components.

## Proof

Smooth f by a small positive convolution on a neighborhood of K. Its oscillation there is finite and the four-term inequality with the same constants holds on each configuration in K. Put $G_a(d)=f(a-d)+f(a+d)$. The progression starting at $a-3d$ with step $2d$ gives
$$
G_a(3d)-G_a(d)\ge c\,\|2Md\|^2 .
$$
Summing along a surviving trajectory gives $\sum_{j<t}\|3^j(2Md)\|^2\le 2\operatorname{osc}_K(f)/c$. Distances and squares here are Euclidean on centered torus representatives.

Use ternary digits of each coordinate of $2Md$; multiplication by $2M$ preserves Haar measure. Whenever a pair of successive digits is neither 00 nor 22, the associated coordinate at that time belongs to $[1/9,8/9]$. Each such position costs at least 1/81 in the sum. There are at most $L=\lfloor162\operatorname{osc}_K(f)/c\rfloor$ exceptional positions, counting all m coordinates. Up to ternary endpoints of measure zero, at most
$$
3^m\sum_{b=0}^{L} {mt\choose b}3^b
$$
words of length t+1 in each coordinate are possible. Choose the first digit and the exceptional positions. At each remaining position the next digit is forced by its predecessor if a continuation is possible. Each word has measure $3^{-m(t+1)}$, proving the upper bound. A ball of initial differences of radius $r3^{-t}$ gives the lower bound when the ball of radius r about the centre is in K. For an infinite survivor the series bound gives $\|3^j(2Md)\|\to0$. Eventually every coordinate has distance below $1/9$ at every subsequent time, so every distance triples until it is zero. Boundedness for all subsequent times forces exact zero.

## An exact graph test for an aligned circle board

If every site of a full periodic orbit lies inside B, summation over the period already gives $2Md=0$. Thus at any centre there are at most 2M periodic differences, even when the compact neighborhood chosen for smoothing varies between orbits.

Take B to be a union of q open cells of length 1/q. Choose an integer p and a centre a on the grid of denominator n=qp. Retain the open cells I of this finer grid for which both a+I and a−I are contained in B. Draw an arrow from cell i to cell j when $j=3i+e\pmod n$ for e=0,1,2 and both cells are retained. If a strongly connected component branches, it supports infinitely many distinct periodic differences. Indeed, two distinct first-return loops at a branching vertex give closed walks with arbitrary periodic concatenations. The inverse ternary branches contract, giving one periodic point for each itinerary. An itinerary lying at a partition endpoint must correspond to one of n geometric points. Each such point has at most two consistently sided itineraries, because the increasing tripling map preserves the side of approach. All remaining periodic points stay inside the required open cells and contradict the bound 2M.

On the 18-grid every selection of 11 open cells has such a branching component. There are 912 cases up to rotation and reflection. A choice p=2 suffices for 902 of them and p=3 suffices for the other ten. This yields an elementary verification of the aligned 5/9 volume bound on this grid with no derivative comparisons. Five ninths is attained by the known two-arc board restricted to its open cells. [Graph verifier](check_tripling_graph.py) · [Attaining construction](FourArc.md) · [Other aligned grids](aligned-arcs/README.md)

There are both continuous and finite limitations on how the orbit test can be used to bound volume. [Obstructions to using only the orbit test](TriplingTestLimits.md)
