# Uniformly popular pairs in every sufficiently long interval of starts

Fix k=3 or k=4. For all sufficiently large N, write α=rₖ(N)/N. There are
absolute constants c,C>0 and a single k-term-progression-free A⊂[1,N]
with |A|≥rₖ(N)/qₖ, where q₃=31 and q₄=7, such that for every integer 0≤h<N and every interval I⊂[1,N−h] of length
\[
 |I|\ge C\alpha^{-2}\log N\,\exp(C\sqrt{\log\log N}),
                                                                    \tag{1}
\]
one has
\[
 |\{x\in I:x,x+h\in A\}|
 \ge c|I|\alpha^2\exp(-C\sqrt{\log\log N}).                     \tag{2}
\]
A simpler choice of parameters gives the same (2) whenever
|I|≥Cα⁻²(log N)². In particular, for every fixed ε>0, all intervals of
length at least N^ε qualify once N is sufficiently large, by Behrend's
bound. Both endpoints of I and the shift h may be chosen after seeing A.

## The prime fiber and the auxiliary residues

Choose a prime N<p≤2N, put L₀=⌊p/4⌋ and take an extremizing k-free
set S⊂[1,L₀] inside F_p. An arithmetic progression of residues in this
short arc lifts to an ordinary one in one of its two directions: all its
consecutive signed differences are in (−p/2,p/2) and congruent. Thus S
is cyclically k-free. At most eight intervals of length L₀ cover [1,N]
for large N, so β=|S|/p≥α/16.

Use the previously constructed cyclic three-free masks. At every large
scale Z there are Q comparable to Z and D⊂Z/Q such that every residue
difference has at least ρ≥Q exp(−C₀ sqrt(log Q)) ordered representations
in D. The modulus may be composite. This is the first stage of the
base-37 construction, taking its large prime at the prescribed scale.
[Uniform mask at every scale](PopularPairsError.md) ·
[Digit and prime-fiber proof](PopularPairs.md)

First choose Z=(log N)². Then ρ/log N→∞ and
ρ/Q≥exp(−C₁ sqrt(loglog N)). For the shorter threshold (1), choose
Z=(log N) exp(B sqrt(loglog N)), where B>C₀+2 is fixed. Indeed
sqrt(log Q)=sqrt(loglog N)+B/2+O_B(1/sqrt(loglog N)). The same two
inequalities follow, and Q is at most a constant times this new Z.

## Two independent colors in each lane

Use two open circle arcs of radius 1/64, centered at 0 and 1/4. For each
r∈D independently sample an affine phase P_r(x)=a_rx+b_r on F_p with both
coefficients uniform in F_p. If an integer x∈[1,N] belongs to lane r, give
it color j∈{0,1} when the residue P_r(x)/p lies in the jth arc. Here z/p
denotes the circle point represented by the integer representative of z
divided by p. For each ordered lane and color, independently sample a
uniform invertible affine map g_(r,j) on F_p. Keep x of color j precisely
when g_(r,j)(x)∈S. All random choices for different lanes are independent.

Any k-term progression among retained sites has constant residue modulo Q:
its first three terms project into the cyclically three-free D. In that
one lane the affine phases of any three consecutive terms form a progression
on the circle. Their centers have midpoint defect within 4/64 of zero modulo
one. This forces j₀−2j₁+j₂=0, since the centers are j/4 and the integer
defect lies between −2 and 2. Thus every term has the same color. The
invertible affine map on this lane and color sends the progression into S.
As p>N, a positive integer step cannot vanish in F_p. This proves k-freeness.

## Many trials have a good pair count

Fix h>0 and I. Write e=h mod Q. If e≠0, choose a set of at least ρ/3
vertex-disjoint ordered pairs (r,r+e) in D greedily. Each pair conflicts
with at most two others. If e=0, use the |D|≥ρ separate lanes as trials.
For each trial use only starts x∈I with x≡r mod Q. As |I|≥2Q, their count
L satisfies L≥|I|/(2Q). Ask for color 0 at x and color 1 at x+h.

For large p each arc contains at least p/64 field residues, so each candidate
has both prescribed colors with probability at least θ=1/4096. This follows
from independent phases when the lanes differ, and from two distinct
evaluations of a uniform affine polynomial when the lanes coincide. The
latter inputs are distinct because 0<h<N<p. The number Y of correctly
colored candidates lies in [0,L] and has mean at least θL. Consequently
Y≥θL/2 with probability at least θ/2.

Condition on the phases in this trial. The two selected color maps are
different and independent even for e=0. Each of the Y candidates survives
with probability β². For two distinct starts the two inputs to either fixed
map are distinct. Their joint retention probability is |S|(|S|−1)/(p(p−1)),
at most β². Thus the number X of retained candidates has mean Yβ² and
variance at most Yβ². If |I|≥C Q α⁻² with an absolute constant C, the good
phase event has Yβ²≥8. Chebyshev's inequality then gives conditional
probability at least 1/2 of X≥Yβ²/2. Unconditionally a trial succeeds with
probability at least θ/4, and success supplies at least θLβ²/4 starts.

The trials for this test use disjoint lanes. A Chernoff bound gives at least
a fixed positive proportion of successful trials with failure probability
at most exp(−c₀ρ). The starts counted in distinct trials have different
residues, so successes add to at least c'|I|α²ρ/Q pairs. For the physical
shift h=0, use separate single lanes and ask for color 0 at x. The same
calculation uses β in place of β² and the one-map two-input inequality.
There are at most N³ tests, and N³ exp(−c₀ρ)<1 for large N. One realization
therefore satisfies every test. The two choices of Z give (1) and its
simpler alternative.

## The same witness can contain an arbitrary prescribed free set

For k=3 put q=31, F={1,3,4,9,21,25}; for k=4 put q=7, F={1,2,4}.
Every prescribed k-free E⊂[1,⌈N/q⌉] can be embedded by a common-difference-q
affine map in a set enjoying (1)–(2).

In both cases F−F=Z/q: the unordered circular distances between its
elements are exactly 1,…,(q−1)/2, each once. The enlarged mask F∪{0} is
cyclically k-free. For q=31, uniqueness of each directed nonzero difference
prevents an internal three-term progression in F. Checking 2F∩F=∅ and
(−F)∩F=∅ excludes those involving zero. For q=7, four terms of a progression
of nonzero step d are distinct, so would have to exhaust {0,1,2,4}.
Their sum is zero modulo seven, forcing the start to be 2d. The four terms
2d,3d,4d,5d would then omit zero. Both finite assertions were separately
checked in Lean. [Finite residue proof](LocalSpareMasks.lean)

Put E in the lane x=1+q(u−1). On each lane r∈F put the same local pair
witness B at scale N'=⌈N/q⌉, restricting to x∈[1,N]. Any k-term
progression stays in one lane and is impossible there. For a given h choose
r,r'∈F with r'=r+h modulo q. For starts x=1+q(u−1)+r, membership in both
copies is exactly u,u+v∈B, where v=⌊(r+h)/q⌋. The u with x∈I form an
interval J of length at least |I|/q−1, and J⊂[1,N'−v]. This includes v=0.
Partition gives αₖ(N')≥αₖ(N)/2 for large N, so the result for B on J
yields (1)–(2) after adjustment of the absolute constants. Choosing E
extremal gives |A|≥rₖ(N)/q, since q intervals of length ⌈N/q⌉ cover [1,N].

## Why the density is measured at N

For each 1≤L≤N/4 and every A⊂[1,N], one can find an interval I of exactly
L starts and a shift 1≤h≤N/2 with at most C L(|A|/N)² pairs. Partition the
first ⌊N/2⌋ sites into disjoint full length-L intervals, discarding the
remainder. Summing over these intervals and all 1≤h≤⌊N/2⌋ counts every
ordered increasing pair at most once. There are at least cN²/L tests.
In particular every k-free A has such a test with count at most C Lαₖ(N)².

Even at L of order N^ε, the expression Lαₖ(L)² cannot give a uniform lower
bound with an absolute constant over all tested intervals and shifts.
For instance put N_j=2^(2^j), L_j=N_(j−1)=sqrt(N_j).
The ratios αₖ(L_j)/αₖ(N_j) are unbounded. Indeed a uniform bound on these
ratios would yield −log αₖ(N_j)=O(j) by telescoping, while the
quasipolynomial upper bound gives −log αₖ(N_j)≥c2^(δj) for some fixed
δ>0. Replacing the factor two in the outer exponent by any constant
a=1/ε>1 and rounding it down before exponentiation proves the same statement
with L comparable to N^ε. The counting upper bound above therefore rules out
such a local-density claim. It even rules out substituting αₖ(L) for αₖ(N)
in (2) while retaining its loss: if the logarithm of the density ratio
were O(sqrt(loglog N_j))=O(sqrt(j)) at all large j, telescoping would give
−log αₖ(N_j)=O(j^(3/2)), with the same contradiction. [Quasipolynomial upper bound, main theorem](https://raw.githubusercontent.com/openai/math/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)
