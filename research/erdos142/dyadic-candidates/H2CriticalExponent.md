# The exact exponent tested by the second child

Write a(N)=r₄(N)/N and y(N)=r₃(N)/N. Define n_m as the first positive
integer at which y(N)≤2^(−m). These lengths exist by Roth's theorem. At n_m
there is equality: monotonicity of r₃ gives n_m−1<2^m r₃(n_m−1)≤2^m r₃(n_m)
when n_m>1. The sequence of lengths is strictly increasing and unbounded.

Use the following established input from the first child. Let Q=max(1,⌊N/10⁶⌋)
and let W(N) be the largest, over all four-term-free A⊂[1,N], of the minimum
over 1≤d≤Q of the maximum over 1≤s≤4 of one plus the number of parallel
pairs of s-spaced triples with displacement d. For every ε>0 the first child
gives W(N)≥c_ε N a(N)^(2+ε). Summing over d gives W(N)≤1+4r₄(N)²/Q.
Since a(N)→0 and Behrend gives Na(N)²→∞, these inequalities imply
\[
 \log (W(N)/N) / \log a(N) \longrightarrow 2 .
\]
This uses only fixed ε estimates, and requires no rate for c_ε.

Put
\[
 \theta_- = \liminf_{N\to\infty}\frac{\log a(N)}{\log y(N)},\qquad
 \theta_+ = \limsup_{N\to\infty}\frac{\log a(N)}{\log y(N)}.
\]
Both indices lie in [0,1]. For an arbitrary real exponent t, the version
of the second child with 1+δ replaced by t holds for every t<2θ₋ and fails
for every t>2θ₋. In particular its existential positive δ is equivalent to
θ₋>1/2. The exact supremum of admissible real t is 2θ₋. At equality the
liminf alone does not decide whether one constant D suffices.

Indeed the rich-triple antecedent in the child costs nothing in this
formulation. If it fails then the common-shift averaging inequality bounds
the same minimum by N y(N)^t with constant one. Thus H₂(t) exactly asks
whether W(n_m)≤D n_m 2^(−tm) for every m, with a harmless adjustment of D
over finite initial m. Now
\[
 -\frac{\log(W(n_m)/n_m)}{m\log 2}
  =(2+o(1))\frac{-\log a(n_m)}{m\log 2}.
\]

## Why checking only the first crossing loses no exponent

For either progression length, an interval of length v≥u partitions into
at most 2v/u intervals of length at most u. Its density is at most twice
the density at u. For n_m≤N<n_(m+1) it follows that
\[
 2^{-(m+1)}<y(N)\le 2^{1-m},\qquad
 a(n_{m+1})/2\le a(N)\le 2a(n_m).
\]
These relations give both θ₋ and θ₊ by taking the corresponding limit
over n_m alone. Partition at successive powers of two to obtain the same
two indices over dyadic lengths. The entire set of subsequential crossing
exponents is the interval [θ₋,θ₊]. To see this, write b_m=−log₂ a(n_m).
Then 0≤b_m≤m and b_(m+1)≥b_m−1. Hence
\[
 b_{m+1}/(m+1)\ge b_m/m-2/(m+1).
\]
An infinite sequence achieving two different limit values has arbitrarily
late downward passages across any strictly intervening level. The vanishing
size of each possible downward step gives a subsequence converging to that
level.

The first-child lower bound and the averaging implication were already
available in the event reduction. The identities here describe their
sharp-exponent consequence and the possible endpoint, without supplying a
strict estimate for θ₋.

## Deterministic sparse lengths and quantitative persistence

Let Dₖ(j)=−log αₖ(2^j) with natural logarithms. The no-carry product and
dyadic partition give, for k=3,4 and l≥1,
\[
 0\le D_k(j+l)-D_k(j)\le D_k(l)+\log 2\le C\sqrt l .
\]
In the last bound use Behrend with an absolute adjustment at small l.
The no-carry inequality follows by putting zero-based digits in intervals
of widths 2^j and 2^l with radix 2^(j+1), so all low second differences
are strictly between minus the radix and plus the radix. This also proves
the same displayed increment bound directly at j=0 after adjusting C.
[Existing dyadic product inequality](Density.md)

Consequently the four-to-three ratio R(j)=D₄(j)/D₃(j), once its denominator
is positive, obeys
\[
 |R(j+l)-R(j)|\le 2C\sqrt l/D_3(j).
\]
Indeed D₄≤D₃, and the denominator at j+l is no smaller than D₃(j).
In particular at arbitrarily late bad scales where R(j)≤θ−η, all
j≤a≤j+cη²D₃(j)² still satisfy R(a)≤θ−η/2 for an absolute c>0.
The same inequality gives persistence of good margins.

Thus to decide whether θ₋>1/2, or simply to compute θ₋ and θ₊, it suffices
to use any increasing grid j_i tending to infinity with
j_(i+1)−j_i=o(D₃(j_i)²). This is a relative-exponent assertion; it does
not claim bounded additive error in Dₖ between grid sites. By Raghavan's
upper bound D₃(j)≳j^(1/6)/log j, any grid with gaps
o(j^(1/3)/(log j)²) qualifies without knowing either extremal sequence.
For example all the dyadic lengths can be replaced by
N_i=2^⌊i^(4/3)⌋. The ratio D₄/D₃ has the same set of subsequential limits
on this sparse family. [Raghavan, Improved Bounds for 3-Progressions, v3](https://arxiv.org/abs/2603.27045v3)
