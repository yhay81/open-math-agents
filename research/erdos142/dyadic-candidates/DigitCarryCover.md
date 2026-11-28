# The cost of removing base-four carries before using a cap-set upper bound

Take N=4ᵈ, an infinite sequence of dyadic lengths. Identify G=(ℤ/4ℤ)ᵈ with {0,…,N−1} by the usual base-four bijection φ. Write C(d)=r₃(G), the maximum number of group elements with no progression of three distinct terms. Call a subset R of G admissible if every proper modular triple (a,b,c) in R with a+c=2b has integer labels φ(a)+φ(c)=2φ(b). Define H(d) to be the minimum number of admissible colors covering G. Define H*(d) by allowing nonnegative real weights on admissible sets, with total covering weight at least one at each vertex.

Then

    2ᵈ binom(d,⌊d/2⌋) ≤ H*(d) C(d) ≤ H(d) C(d) ≤ (1+ln N)N + C(d).

In particular the upper estimate H*(d) C(d) for the true r₃(4ᵈ) is always at least a constant times N/√(log N). This applies even with the optimal modular cap bound and the best possible fractional choice of admissible digit sets. A weighted cover gives an actual upper estimate in this way because a progression-free integer set meets each admissible color in a modular cap.

## A single layer that detects the loss

For modular digits aᵢ,bᵢ,cᵢ∈{0,1,2,3}, the defects aᵢ−2bᵢ+cᵢ lie in {−4,0,4}. If the lifted labels form an integer progression, then the base-four weighted sum of these defects is zero. After division by four the coefficients lie in {−1,0,1}; reduction modulo four and induction show that every coefficient is zero. Thus all coordinates of a rectified triple are ordinary midpoints.

Put f(x)=(x²−3x+2)/2, which takes values 1,0,0,1 on the four digits. Put Q(a)=∑ᵢ f(aᵢ). When the individual coordinates are ordinary midpoints one has

    Q(a)−2Q(b)+Q(c) = ∑ᵢ (aᵢ−bᵢ)².

The right side is strictly positive for distinct a,b. Thus each intersection of an admissible R with a level Q=h is a modular cap. The layer Q=⌊d/2⌋ has size precisely 2ᵈ binom(d,⌊d/2⌋), since in each position both levels admit two digits. Summing the covering weights on just this layer gives the lower bound on H*(d) C(d). In particular, for integer sets of three-term-free digits this is an obstruction to the uniform covering argument, not a lower estimate of that size for r₃(4ᵈ).

The group translates of a largest cap are admissible covers. Assigning the same weight 1/C(d) to each of the N shifts gives H*(d)≤N/C(d). For ordinary colors, a uniformly random shift hits fraction C(d)/N of any fixed uncovered set in expectation. Greedy covering, or a union bound over independent shifts, gives H(d)≤⌈(1+ln N)N/C(d)⌉. This proves the upper estimate. Croot, Lev and Pach show C(d)≤4^(γd) with an absolute γ<1, so the number of admissible colors must grow exponentially. [Croot–Lev–Pach, original theorem](https://annals.math.princeton.edu/2017/185-1/p07)

## The exponential rates match

The product of two caps in these groups is a cap: a proper modular three-term progression has a step of order four in at least one factor, and the projection there is proper. Hence C(d) is supermultiplicative and Λ=lim C(d)^(1/d) exists. Both H(d)^(1/d) and H*(d)^(1/d) tend to 4/Λ by the bounds above. Their exponential rate cancels the cap bound's density saving exactly.

For the maximum size M(d) of one admissible digit class, C(d)≤M(d)≤(d+1)C(d), since every Q layer in one class is a cap. Thus M(d)^(1/d) tends to Λ as well. This restricts any proof that first rectifies arbitrary subsets of base-four digits on fixed classes and then applies a modular cap bound on each entire class.
