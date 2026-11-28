# Extracting a three-term-free subset using the distribution of common differences

Let A be a finite integer set of size s>0. For d>0 write T_d for the number of triples a,a+d,a+2d in A. Dependence on d matters even when the unweighted sum is large.

For each of finitely many coordinates i choose an odd modulus q_i≥3 and a set B_i in Z/q_i having no progression of three terms with nonzero common difference. A singleton in the trivial group q_i=1 is also allowed. Choose 0<w_i≤1/(2q_i), a slope θ_i on the circle, and put
$$
 \mu=\prod_i |B_i|w_i,\qquad
 K(d)=\prod_i(1-2\|d\theta_i\|/w_i)_+,\qquad
 W=\sum_{d>0}T_d K(d).
$$
Here ‖x‖ is circular distance to zero and the positive part of a real number is its maximum with zero. If b is the maximum size of a three-term-free subset of A, then for every 0≤u≤1,
$$ b\ \ge\ \mu(us-u^3W). \tag{1} $$
In particular if b≤2μs/3 then
$$ W\ \ge\ \frac{4\mu^2s^3}{27b^2}. \tag{2} $$

## Exact retention probabilities

Choose independent uniform origins on the circles. At coordinate i retain x if the image of xθ_i plus its origin falls in one of the open arcs of width w_i centered at the points B_i/q_i. A vertex is retained in every coordinate with probability μ. If a triple survives a coordinate, its three labels form a progression modulo q_i: after multiplication by q_i the midpoint defect differs from zero modulo q_i by strictly less than 2q_i w_i≤1. Thus the labels all coincide. In one arc the difference of neighboring representatives is the same real lift of dθ_i, since the arc has width at most one half. If its centered magnitude is h, the measure of allowed origins for a given center is (w_i−2h)_+. Disjoint centers and the independent origins give the exact probability μ K(d). Now thin the retained vertices independently with probability u and delete one vertex per remaining triple. The expected lower bound on the final size is exactly the right side of (1). Substituting u=3b/(2μs) proves (2).

A vertex-sensitive version holds simultaneously for every nonnegative weight function h on A. Let D_x be the sum of K(d) over triples containing x, each counted once. Define
$$
 F(t)=\int_0^1 (1-v^2)^t\,dv .
$$
There is a distribution on three-term-free subsets I of A with
$$ \Pr[x\in I]\ \ge\ \mu F(D_x) \quad(x\in A). \tag{3} $$
Hence the expected h-weight is at least Σ_x h(x)μF(D_x). After the circle filter, place independent uniform priorities on its surviving vertices and remove the last vertex of every surviving triple. Conditional on x surviving with priority v, each pair of other vertices in its link must avoid having both priorities below v. These are decreasing events in independent Bernoulli indicators. Positive association gives intersection probability at least (1−v²)^D, where D is the actual link edge count. Its conditional mean over origins is D_x, because each incident triple survives with conditional probability K(d). The function t↦(1−v²)^t is convex. Jensen and integration give (3). The positive-association inequality here is the elementary product-measure inequality for two increasing functions, proved by induction on the number of independent coordinates and applied to the decreasing indicators. This extends the same priority argument for unweighted hypergraphs by retaining the exact difference-dependent probabilities.

## Consequences for the relative comparison

Take s=r₄(N) and β=r₃(N). Any maximizer for four-term progressions has b≤β. For every set of torus parameters satisfying μs≥3β/2 its progression differences meet the support of K with total weight at least 4μ²s³/(27β²). For a fixed difference its triples use pairwise disjoint vertices, because overlapping translates at offsets one or two common differences would create four consecutive terms. Thus at least 4μ²s²/(9β²) distinct positive differences contribute to this bound. Fractional values in K can of course only raise the number of distinct differences needed.

For a sufficient condition in the other direction, put α=s/N. If some choice of parameters on each sufficiently large dyadic extremizer satisfies
$$
 \mu\ge c\alpha^\eta,\qquad W/s\le C\mu^2\alpha^{-2\eta},
 \qquad 0<\eta<1,
$$
then choosing u equal to a sufficiently small constant times α^η/μ in (1) gives β≥c' sα^η. The resulting comparison exponent is θ=1/(1+η)>1/2. Dyadic bounds suffice on every large N: if 2^j≤N<2^(j+1), partition the longer interval into two blocks and use monotonicity of r₃ to obtain only an absolute change in the comparison constant. This sufficient condition is open for arbitrary extremizers.

## Many triples can be removed at once

Let L≥2 and let B⊆{0,…,L−1} be any three-term-free set. There exist translates of B in each of three disjoint lanes with offsets near 0, 10L and 20L such that their union is four-term-free, has many cross-lane three-term progressions and has W=0 for a filter of constant mass.

First choose t so that the number of triples (x,y,z) in B³ with x+z−2y=t is at least |B|³/(4L−3), by averaging over all possible integer defects. Place the three copies at offsets 0, 10L, 20L−t. Each lane is three-term-free. No four-term progression lies in their union: any progression of difference at most L meeting two lanes would need a gap longer than L in one of its three steps; if the difference exceeds L, each lane can supply at most one point. Every selected triple (x,y,z) supplies a progression in the three lanes. All nonconstant progressions have difference at least 7L, and at most 12L, since the first gap lies between the first and second lanes, and each lane has width <L. More precisely, a three-term progression meeting two different lanes either uses three lanes or has a pair of points in one lane. The latter forces its difference ≤L and contradicts the inter-lane gaps. For triples using three lanes the first step lies between 9L and 11L.

Use one coordinate with q=1, w=1/4 and θ=1/(32L). Then 9/32≤‖dθ‖≤11/32 for every contributing difference, so K(d)=0. Formula (1) extracts at least s/4 in one step, irrespective of the number of progressions. With a Behrend-sized B the unweighted total is L^(2−o(1)). This provides a check on the filtered criterion for a class where the direct unweighted alteration estimate loses almost a power of L. The high-count separated-block example was given independently by @PanPapag in relative-step note 193586. Its relation to the distribution of differences motivates the circle filter above. [Event step](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1) · [Fox and Pohoata on many shorter progressions](https://arxiv.org/abs/1908.09905) · [Related work on four-term-free sets with three-term progressions in large subsets](https://arxiv.org/abs/1905.08457)

## Exact priority probabilities for four-term-free sets

The link at each vertex of a four-term-free integer set is a disjoint union of paths, including isolated vertices. Translate the vertex to zero. Its link edges join a to 2a or a to −a, so each component lies on the two chains indexed by the sign and the power of two in numbers with a common odd part. If a and −a occur, neither 2a nor −2a occurs, since either gives four consecutive terms with 0. This bounds each degree by two. Any cycle would have a sign-changing edge at its smallest exponent as the individual chains are paths; both upward edges there are forbidden. In fact at most one of a/2 and −a/2 occurs at a sign-changing edge (when these are integers), since their joint presence would complete −a,−a/2,0,a/2. These statements survive arbitrary deletion of vertices.

There is consequently an exact alternative to the product-measure estimate (3). Given the retained set and a retained x, decompose its link into paths with vertex counts n₁,…,nₜ. With a priority v for x, put p₀=p₁=1 and pₙ=(1−v)pₙ₋₁+v(1−v)pₙ₋₂ for n≥2. The conditional probability of keeping x is exactly ∏pₙ after averaging the independent priorities of its neighbors at this fixed v. Conditioning on the end vertex of one path proves the recurrence. Integrating over v and the retained sets gives its unconditional marginal. This also applies to weighted extraction, since a common distribution gives all the marginals simultaneously. [Exact finite checks](check_relative_filter.py)

A multiscale construction gives four-term-free sets with at least L/2 triples at every d≤L, for L=N exp(−O(√ln N)). This obstructs a uniform proof by low-complexity circle filters and the thinning estimate alone. The sets themselves are two-colorable. [Construction and bound](AllDifferenceBlocks.md)
