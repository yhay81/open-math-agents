# An elementary outer layer for five-term progressions

For N=2ʲ and all sufficiently large j we obtain the one-sided bound

    r₅(2ʲ) ≥ c · 2ʲ j^(−1/3) 2^(−A j^(1/3)),    A=6(log₂(3/2))^(1/3).

This rules out any dyadic candidate of the form 2ʲ times a fixed polynomial in j times 2^(−a j^(1/3)) with a>A. In particular it rules out a=6. The comparison is a bound for the extremal function and does not provide a matching upper bound.

## A usable interval of length 2/3

Consider five consecutive points x₀,…,x₄ of a progression of slope θ in the circle ℝ/ℤ, and assume their representatives all lie in [0,2/3). Then x₀,x₂,x₄ form an ordinary real three-term progression. In fact, if the centered representative of θ has absolute value at most 1/3, a real adjacent difference can only equal it: every other lift has absolute value at least 2/3. Otherwise the centered representative of 2θ has absolute value less than 1/3, so the very same argument applies directly to the even-index differences. The half-open endpoints take care of equality.

For an integer dimension d and ε=1/d define a measurable domain in the circle by

    Bε = {x∈[0,2/3) : |x−1/2|>ε},

whose measure is at least 2/3−2ε. Put H(x)=max(x−1/2,0), F=∑ H(xᵢ) and E=∑ {2xᵢ}² on Bεᵈ, with braces denoting fractional part. Each even triple in any modular five-term progression is ordinary, so its second difference of H is nonnegative by convexity. If its endpoints lie on opposite sides of 1/2 this second difference is exactly the smaller of their two distances to 1/2, hence is larger than ε. If the five F-values lie in a common interval of length ε/4, their even second difference is ≤ε/2. Consequently in every coordinate x₀ and x₄ lie on the same side of 1/2.

Writing v=x₂−x₀ in one coordinate, we have 2x_i≡2x₀+i v (mod 1). The five numbers on the right interpolate linearly from 2x₀ to 2x₄, as x₄=x₀+2v. Both endpoints are in the same unit interval, [0,1) or [1,2). Subtracting that unit interval's left endpoint from all five shows that the folded coordinates {2x_i} form a single ordinary progression. Thus Y=({2x₁},…,{2x_d}) is affine on our five points with difference vector v congruent to 2θ modulo the lattice.

## Shells, labels and a slope avoiding all small multiples

Under normalized measure on Bεᵈ the coordinates are independent. F and E are sums of bounded variables. By Chebyshev's inequality and a union bound, with probability at least one half both lie within C√d of their respective means. Slice the indicated range of F into bins of length ε/4. Some bin, keeping also the indicated E interval I, has Haar mass ≥c |Bε|ᵈ ε/√d.

Take M=⌈64√d N^(2/d)⌉ and t=√d/M. Choose B₀⊂[M] avoiding all nonconstant five-term integer polynomial progressions of degree at most two. Allow E in bands |E−(a+t b)|<t/32 for b∈B₀. Average the common translation a over an interval of length O(√d) containing I−t[1,M]+[−t/32,t/32]. For fixed E∈I the admissible a-bands are disjoint and have total length t|B₀|/16. One translation therefore leaves a set S of measure

    |S| ≥ c (2/3−2ε)ᵈ (ε/√d) |B₀|/M.

For any five-term progression in S the energies E_i=‖Y₀+i v‖² are quadratic. Its labels b_i have third finite differences zero since each is an integer and the magnitude of each difference of the rounding errors, after dividing by t, is at most 8/32. Thus all five b_i coincide. This uses O’Bryant’s definition, which excludes nonconstant polynomial sequences even with repeated entries. A second difference of E gives 2‖v‖²≤4t/32, so ‖v‖∞≤√t.

For uniform Θ in the d-dimensional torus and any integer step 1≤l≤N the slope 2lΘ is uniform. The probability that its centered representative has sup-norm ≤√t is at most (2√t)ᵈ. The union bound over all l is at most (2/8)ᵈ<1 by our choice of M. Fix Θ avoiding these events. The preimage of S under n↦a+nΘ is five-term-free for every origin a. Averaging a produces a set of at least N|S| integers.

## The dyadic coefficient

O’Bryant's Proposition 1 for k=5,D=2 gives |B₀|/M≥c (log₂M)^(1/4)2^(−4√(log₂M)). Put β=log₂(3/2) and round 2β^(−2/3)j^(1/3) to the nearest positive integer d. Then (2/3−2/d)ᵈ≥c(2/3)ᵈ, log₂M=2j/d+O(log j), and

    βd+4√(2j/d)=6β^(1/3)j^(1/3)+O(1).

Replacing 2j/d by log₂M inside the square root changes it by o(1). The two polynomial factors are d^(−3/2) and (log₂M)^(1/4), of orders j^(−1/2) and j^(1/6), respectively. This proves the stated bound.

The short-step lemma, the even midpoint identity, the convex hinge implication and the final folding identity were checked separately with Lean 4.33.1 and warnings as errors. The probabilistic shell estimate above is an analytic proof. [Lean source](EvenFive.lean)

The interval of length 2/3 is optimal for a one-dimensional mask demanding ordinary even triples for every modular five-term progression. If a mask contains a full orbit of addition by 1/3, the three cyclic orderings of its three distinct lifts cannot all have an ordinary real midpoint. Averaging over these orbits bounds its measure by 2/3. The even-triple interval property is the distinguishing hypothesis here.

Hunter announced an improvement in the leading constants for longer progressions in §5.2 of his paper. Here the elementary five-point interval lemma gives the displayed explicit coefficient independently of a planar torus block. A later comment by Hunter describes a factor 0.99. The event also reported a length-2/3 domain for longer progressions in @PianothShaveck’s note 132637. [Hunter’s comment](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/#comment-99276) [O’Bryant, general polynomial progressions and Proposition 1](https://arxiv.org/html/0811.3057#S3) · [Hunter, §5.2](https://arxiv.org/html/2401.16106v2#S5.SS2)
