# Flat tests and popular six-point patterns in the same four-free set

Write x=r₄(N)/N and let F be a family of complex-valued tests on [1,N]
of modulus at most one. Include the constant test 1. Fix ε>0 and
0<η≤1/10. Put

    L = log(2N |F|/η),      Q₀ = ⌈C η⁻⁴ L³⌉.

Assume N/Q₀ is sufficiently large in terms of ε and Q₀ is sufficiently
large in absolute terms. There is a four-free A⊂[1,N] such that

* |A|≥cε N x^(1+ε/2) η²/L.
* For each f∈F, the absolute difference between its average on A and
  on [1,N] is at most C₁η.
* For every integer 0≤h≤N/10⁶, some s∈{1,2,3,4} has at least
  cε N x^(2+ε) η⁴/L² starts n with
  n,n+s,n+2s,n+h,n+h+s,n+h+2s all in A.

Here cε denotes a positive constant depending only on ε. The constant C
in the definition of Q₀ can be enlarged absolutely. All tests and shifts
use a single set. The interval and periodicity details below also give
the same bound for all h≤N/4 when N is sufficiently large.

## The order of the moduli

Use the established cyclic anchor theorem, with its fixed multiplier K=1,
at n₀=⌊N/Q₀⌋. It provides an integer M∈[n₀/16,n₀/2] and U⊂ℤ/M that
excludes all four-term progressions with nonzero step, even those with
repeated terms. It gives, for all v∈ℤ/M,

    |U∩(U−v)| ≥ cε M x^(2+ε).

Indeed α₄(n₀)≥x/2 by interval partition. Summing over v gives
|U|/M≥√cε x^(1+ε/2). Let s₀=|U|. The input may have composite M.
[Kernel-checked cyclic input, theorem anchors](official-h1/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H1.lean#L2601)

Only now choose the low prime Q, with N/(3M)≤Q≤2N/(3M), using
Bertrand's postulate (apply it to ⌊N/(3M)⌋). Thus Q is comparable
to Q₀ and H=QM lies between N/3 and 2N/3. Represent each integer n as
Q t+r, with r∈[0,Q−1]; the high coordinate t is read modulo M.
No coprimality between Q and M is needed.

## Low clusters and conditioning

Independently select each labeled cluster (z,s), with z∈ℤ/Q and
s∈{1,2,3,4}, with probability ρ=c(η²/Q)^(1/3), where c is a small
absolute constant. Its low sites are z,z+s,z+2s, computed modulo Q.
Let G require that selected clusters be pairwise disjoint and their union
be cyclically four-free. Two facts about this conditioning are needed.

First,

    Pr(G) ≥ exp[−C₂(Qρ²+Q²ρ⁴)].

To see this, list every pair of intersecting distinct labeled clusters,
and every assignment of a containing cluster to each point of each proper
cyclic four-term progression. Each site has at most 12 possible labels.
There are O(Q) intersection pairs. A four-term witness assigning four
distinct clusters has O(Q²) choices. If a cluster is repeated, it
determines the progression difference up to one of a bounded number of
values, by the positions assigned to it, so these assignments total
O(Q). At least two distinct clusters are required. Thus the sum of the
probabilities of all forbidden witnesses is O(Qρ²+Q²ρ⁴). Their
complements are decreasing events in a product measure. Harris's
inequality bounds the probability of their intersection below by the
product of their individual probabilities. Use log(1−a)≥−2a for a≤1/2.

Second, with conditional probability 1−o(1), each nonzero residue e
has a single s≤4 and ≥c₃Qρ² disjoint pairs of selected s-clusters
starting at r,r+e modulo Q. Both clusters stay inside [0,Q−1] when
read as ordinary triples. For e=0 there are at least as many individual
no-wrap clusters of one common step, using the source clusters for e=1.
This follows from the safe-step and conditional matching proof in
*EveryShiftRandomClusters*. Its proof required only that
C₄(ρ+Qρ³)≤1/2 and Qρ²≫log Q. The latter holds with an arbitrarily
large implicit constant since Qρ² is comparable to c² C^(1/3)L,
whereas log Q≤O(L). In particular its union-bound error tends to zero.
The proof is conditional on G and does not divide this error by Pr(G).
[Safe steps and conditional matchings](EveryShiftRandomClusters.md)

## Simultaneous concentration on the prescribed interval

Independently attach a uniform displacement u∈ℤ/M to each candidate
cluster, even before selection. A selected cluster places U+u in each
of its three high fibers. For f∈F sum its values at all the resulting
sites in [1,N], counting multiplicity, and denote this sum by Y(f).
Before conditioning, the contributions of the 4Q cluster variables are
independent. Each integer n∈[1,N] belongs to 12 candidate low labels.
The probability that a specific label is selected and covers n in its
fiber is exactly ρs₀/M, independent of n. In particular

    E Y(f) = θ ∑ₙ f(n),      θ = 12ρs₀/M.

This identity includes both partial periods at the interval endpoints.
An individual label contributes at most 9s₀ in absolute value: each
high site on one of its three low lanes occurs at most three times
in [1,N], since N≤3H. Its variance (in squared magnitude) is at
most 81ρs₀². Bernstein's inequality for the two real components gives

    Pr( |Y(f)−E Y(f)| > ηρQs₀ ) ≤ 4 exp(−c₅η²ρQ).

Now Q²ρ⁴/(η²ρQ)=c³ and Qρ²/(η²ρQ)=ρ/η²
=c/(Qη⁴)^(1/3). Choose c small and then C large. The loss from dividing
by Pr(G) is at most exp(c₅η²ρQ/2). Finally η²ρQ is comparable to
c C^(2/3)L², so a union bound over F succeeds with conditional
probability tending to one. Both the test estimates and the low matching
event therefore hold simultaneously. On G the multiplicity in Y is one.
Since N/M lies between 3Q/2 and 3Q, θN is comparable to ρQs₀. The test
1 gives |A|=(1+O(η))θN, and replacing θ by |A|/N in each test sum costs
at most O(η)|A|. This proves the concentration and the size estimates
since ρ is comparable to η²/L.

Real polynomial frequencies are included by a finite net. For degree
d fixed and f(n)=exp(2πi∑_{i=1}^d t_i n^i), take coefficient grids
modulo one with spacing at most η/(10d N^i). Each resulting function
lies within η in sup norm of a grid test, for arbitrary real t_i. The
logarithm of the grid size is O_d(log N+log(1/η)). In particular no
rationality assumption, Fourier completion or equidistribution bound
for the particular coefficients is used.

## Four-term avoidance, seams and all physical shifts

On G any integer four-term progression in A has difference zero modulo
Q, by low avoidance. If its positive difference is Qd, all four sites
are in the same low lane and their high coordinates form a progression
of step d modulo M in one translate of U. Hence M divides d. A positive
multiple of H cannot be a progression step in [1,N] because 3H≥N.
This proves ordinary four-term avoidance across every periodic seam.

Fix h≤N/4 and a low matching at e=h mod Q with its step s. For one
matched pair write r and r′ for its starts as integers in [0,Q−1].
Then r+h=Qb+r′ for an integer b. The starts n=Qt+r in [1,H] run once
through every t modulo M, including when r=0. The first ordinary
triple uses the single high fiber U+u at its three low sites. The
second uses U+u′ at high coordinate t+b throughout. This holds
because of the no-wrap restriction on these particular low triples.
The number of such n realizing all six points is precisely
|U∩(U−(b+u−u′))|. This formula includes e=0 by taking the same
cluster, with u′=u. All six sites lie in [1,N] since
H+h+8≤2N/3+N/4+8≤N for large N. Distinct matched pairs have distinct
source residues, so their start counts add. The result is at least
cε Qρ² M x^(2+ε), as claimed.

## Consequence for a restricted first-crossing upper bound

Let y=r₃(N)/N at a first crossing. If the pending six-point suppression
estimate holds on all sets passing these flat tests at tolerance y^a,
apply it to the set above with η a small absolute multiple of y^a.
The alternative of too few short triples is handled by the existing
averaging lemma, exactly as in the original reduction. For a polynomial
number of tests (and for all fixed-degree real polynomial phases by the
net), L=O(log N) and Q₀=N^{o(1)} by Behrend. Raghavan's upper bound
gives L²≤y^{-o(1)}. Comparing the uniform lower count to C N y^(1+δ)
therefore gives

    x^(2+ε) ≪ y^(1+δ−4a−o(1)).

For δ>4a one can choose ε>0 small enough to obtain a true exponent
strictly above 1/2 in the four-to-three density comparison. At tolerance
any inverse fixed power of log N, the 4a loss is replaced by o(1).
This transfers an upper estimate on this restricted class; the upper
estimate itself remains open. The concentration and simultaneous
six-point construction here are paper arguments.
