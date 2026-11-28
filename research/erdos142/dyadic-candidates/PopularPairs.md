# A sharp exponent for the least popular shift of a progression-free set

For k=3 or 4 put αₖ(N)=rₖ(N)/N. Define Fₖ(N) as the largest, over k-term-free subsets A of [1,N], of the least number of pairs x,x+d in A among the shifts 1≤d≤N/8. For every ε>0 and all sufficiently large N,
$$
 c_ε N α_k(N)^{2+ε} ≤ F_k(N) ≤ C N α_k(N)^2 .
$$
In particular log(N/Fₖ(N))/log(1/αₖ(N)) tends to **2**, also on powers of two. The comparison determines the exponent of this pair statistic relative to the actual extremal density. It does not determine that density.

For k=4 the same exponent holds for a statistic requiring **two disjoint parallel triples**, and even when restricting the maximizing sets to those of size at least r₄(N)/2. For each 1≤d≤10⁻⁶N choose a step s≤4 and count disjoint six-point sets {x,x+s,x+2s,x+d,x+d+s,x+d+2s}. Maximize this count for each d, then take its minimum over d and its maximum over the four-free sets. The ratio of logarithms for this statistic also tends to 2. The cap s=4 is optimal at d=3. [Residue templates and packing](EveryShift.md)

A second construction bounds the multiplicative loss relative to the averaging upper bound by exp(O(√loglog N)), simultaneously for every shift. [Explicit error and two-period construction](PopularPairsError.md)

## Cyclic digit labels

The ten residues B={0,1,3,7,17,24,25,28,29,35} in Z/37 have no nonconstant three-term progression, and every difference is represented by at least two ordered pairs of elements. Both claims use only the 37 possible differences. The set {0,1,2,4} modulo 7 also has two representations at each nonzero difference and is four-term-free. [Finite checks](check_popular_pairs.py)

In general let B⊂Z/b be cyclically k-term-free (every progression with nonzero step is forbidden, counting terms with repetitions), with at least ρ≥2 ordered representations per difference. Take the base-b integers with t digits in B as labels T⊂Z/H, H=bᵗ. If a modular k-term progression lies in T, its low digits force the step to vanish modulo b. The digits then agree and removing the common digit reduces the progression to Z/(H/b). Induction proves freeness. Every shift e modulo H has at least ρᵗ ordered representations. At each digit, given its incoming carry, one may choose at least ρ distinct first digits such that adding the shift digit and carry gives another allowed digit modulo b. The final carry is discarded. In particular |T|≥ρᵗ.

## Independent affine images in the fibers

Let X be large, fix K≥2, write α=rₖ(X)/X, and choose
$$
 t=\lceil \log_ρ(1000\log X/α)\rceil,qquad H=b^t .
$$
Here b and ρ are fixed while X tends to infinity. Behrend's lower bound α≥exp(−C√log X) gives H=X^o(1). By Bertrand choose a prime p between X/(2KH) and X/(KH), allowing a relative o(1) adjustment for integer endpoints if needed. Equivalently one may use the prime number theorem to choose p strictly inside these bounds for large X. Then M=Hp is between X/(2K) and X/K, and p is coprime to H.

Let S be an extremal subset of an interval of length L=⌊p/4⌋, with s=rₖ(L). Subadditivity gives rₖ(X)≤⌈X/L⌉s, hence s/p≥α/6 for all sufficiently large X. The residues of S in Z/p are cyclically k-term-free: in an interval of length p/4 two consecutive integer differences agreeing modulo p agree as integers. Independently at each u∈T place a uniformly random invertible affine image Sᵤ of S in the corresponding fiber of Z/H × Z/p. The resulting set U is cyclically k-term-free by projection to its first coordinate, followed by its fiber. The Chinese remainder theorem identifies the product with Z/M.

For a nonzero shift (e,v) with e≠0 the label pairs u,u+e form a graph of maximum degree two. Greedy selection gives at least ρᵗ/3 vertex-disjoint directed pairs: each chosen edge conflicts with at most two others (for order two, the matching count is at least half the number of directed pairs). For each selected pair the intersection size Y=|(Sᵤ+v)∩Sᵤ₊ₑ| has mean s²/p by independent random translations, and is at most s. For e=0 and v≠0 use all labels independently. A uniform nonzero dilation makes the expected self-intersection s(s−1)/(p−1)≥s²/(2p) for large s. The zero shift itself supplies |T|s pairs.

In each nonzero-shift test, the variables Y/s lie independently in [0,1], with total mean μ≥ρᵗs/(6p)≥ρᵗα/36. The elementary multiplicative Chernoff bound gives probability at most exp(−μ/8) of obtaining less than half their total mean. This bound follows by applying Markov to exp(−ΣY/s) and using exp(−x)≤1−(1−exp(−1))x on [0,1]. With the specified t a union bound over at most M≤X shifts leaves a positive probability that simultaneously each has at least cρᵗs²/p pairs. This proves the cyclic bound
$$
 \min_v |U∩(U-v)| ≥ c_{b,K} X α^2 (α/\log X)^η,
 \qquad η=\log_ρ b-1.
$$
Indeed ρᵗp is comparable to X(ρ/b)ᵗ for fixed K and b, and rounding t up costs only a fixed constant.

## Reusing the resulting cyclic set as a digit alphabet

First apply the argument with b=37, ρ=2 and k=3, and the Behrend bound for α. It produces arbitrarily large cyclic three-term-free alphabets at moduli M with at least M exp(−C√log M) representations of every difference. Such an alphabet is also k-term-free for every k≥3, since no nonzero-step three-term progression occurs. Given any prescribed positive η₀, fix one resulting alphabet of size modulus b so large that its integer minimum representation count ρ has log_ρ b−1<η₀. The modulus may be composite. Freeness and the digit carry proof above apply verbatim. A second application with the genuine extremal value rₖ(L) now makes η arbitrarily small.

For k=3,4 one has α≤C(log X)^(−a) for some absolute a>0 by Green and Tao for four terms and containment for three. Hence log X≤(C/α)^(1/a). Fix the alphabet with η(1+1/a)<ε. The cyclic lower bound is at least c_ε X α^(2+ε). This part needs neither a comparison between r₃ and r₄ nor the 2026 all-length preprint. [Green and Tao](https://arxiv.org/abs/1705.01703) · [Behrend](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

Take X=N and K=2, so N/4<M<N/2. Lift U to the two full periods [0,2M−1]. A proper k-term integer progression projecting to a constant has step at least M and cannot fit even three terms. A progression with nonconstant projection is excluded by U. Every modular pair of shift 0≤d<M has a distinct ordinary lift starting in [0,M−1]. Translation by one now gives a subset of [1,N] and the asserted lower estimate on all shifts d≤N/8. The upper bound is the average over those shifts: the total number of positive-difference pairs is at most rₖ(N)²/2.

For the six-site statement take k=4, X=N and K=400000, and use the same doubled interval as the set of anchors C in the companion 29-block construction. Here N/800000<M<N/400000. Its largest tested anchor shift ⌊d/29⌋ for d≤10⁻⁶N is below M. The local coordinates in each residue block are at most 58M+36. With label positions at most 121 and spacing 2(58M+36)+1, the packed blocks lie below N/16 for all sufficiently large N, since 243·58/400000<1/16. For each d, the number of disjoint six-site sets is at least one third of the cyclic pair bound, including the same-residue case. Adjoining the extremizer on the last half preserves four-freeness as proved in the companion note. Each disjoint configuration uses a distinct ordinary pair of shift d, giving the matching averaged upper bound. Szemerédi gives α→0, so constants disappear after dividing logarithms. [Templates and disjointness proof](EveryShift.md)

More generally, before using the polylogarithmic upper bound, the argument gives X αₖ(X)²(αₖ(X)/log X)^η for arbitrarily small fixed η and every fixed k≥3. Any established polylogarithmic upper bound for that k removes the logarithm at the cost of an arbitrarily small power of αₖ.
