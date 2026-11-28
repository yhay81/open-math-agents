# Exact extremal numbers on a dyadic strip

Let rₖ(N) be the largest size of a subset of [0,N−1] with no nonconstant k-term arithmetic progression. Its complement meets every k-term progression. Call the complement points holes. The results below allow k to grow. They do not determine the fixed-k asymptotic in the event.

## When the disjoint-block upper bound is exact

For integers 2≤q<k put P=max{1≤v≤k : gcd(v,d)=1 for 1≤d≤q}. Then

    rₖ(qk) = qk−q    if and only if    (q−1)(k−P) ≤ k−1.       (1)

Partition into q blocks of length k. Each needs a hole. If there are exactly q, write them in order as xᵢ=ik+tᵢ with 0≤tᵢ≤k−1. Adjacent gaps are at most k, since a larger gap leaves k consecutive points free. Thus tᵢ decreases weakly, and the deficits k−(xᵢ₊₁−xᵢ) sum to at most k−1.

Fix adjacent holes and any d between 2 and q. Select d consecutive blocks containing the pair. Those blocks contain d disjoint k-term progressions of difference d, one in each residue class. Their d holes must have distinct residues modulo d. In particular, no prime at most q divides an adjacent gap. Hence each gap is at most P. Summing the deficits proves necessity.

Conversely place q holes at xᵢ=k−1+iP for 0≤i<q. Their first point is k−1 and their last is at least qk−k by (1). Every possible difference d satisfies 1≤d≤q, since q<k. In each residue modulo d the first d holes give one representative, at most k−1+(d−1)P≤kd−1. The last d holes do likewise, at positions at least qk−k−(d−1)P≥qk−kd. Consecutive hits in the same residue are dP≤dk apart. Thus along each residue class every k consecutive sites meet a hole.

The [complete test for every interval length](MersenneSaturation.md) also handles the remainder when k does not divide N. It has been checked for the actual extremal function in Lean 4.33.1.

## The Mersenne diagonal

For k=2q≥6, (1) holds exactly when k−1 is prime. If k−1 is prime it serves as P. Otherwise k−1 has a prime divisor at most q and k,k−2 are even. Hence P≤k−3 and 3(q−1)>k−1. In particular for a≥3,

    r_{2ᵃ}(2^{2a−1}) = 2^{2a−1}−2^{a−1}   iff   2ᵃ−1 is prime.

This upper bound fails at every composite a≥4. When k−3 is prime and k≥16 in the composite k−1 case, deleting all positive multiples of k−3 from [1,qk] costs exactly q+1 holes, and hence gives the exact size qk−q−1. Examples include r₁₆(128)=119 and r₆₄(2048)=2015. In contrast r₃₂(512)=496.

For even q≥4, whenever equality holds **every** extremal complement consists of q holes equally spaced by k−1. Indeed the first and last runs of q−1 blocks each have all distinct residues modulo q−1. Comparing the two complete residue lists gives x₀≡x_{q−1} mod q−1. The q−1 positive deficits are all odd because each gap is coprime to 2. Their odd sum lies between q−1 and 2q−1 and is divisible by q−1. It equals q−1. Thus all the deficits are 1. The first hole can lie at any of q−1,…,k−1 inclusive: this places the last at or beyond qk−k, and the residue argument above applies. Exactly q+1 extremal subsets result.

For k=2q+1≥7, equality in (1) holds exactly when k or k−2 is prime. If neither is prime, neither is q-rough and k−1,k−3 are even, so P≤k−4 and 4(q−1)>k−1. Conversely either prime gives k−P≤2. Thus for every k≥6 and q=⌊k/2⌋, equality is equivalent to the presence of a prime in [k−2,k].

## The exact correction across dyadic lengths

Let k=2ᵃ, p be the largest prime below k and g=k−p. When k≥4g² and a≥3, for **each** 1≤t≤a,

    rₖ(2^{2a−t}) = 2^{2a−t} − 2^{a−t} − ⌊g/2ᵗ⌋.             (2)

For example r₂₅₆(32768)=32638 since p=251 and 128+⌊5/2⌋=130. The correction can exceed one even with both length parameters powers of two.

For the proof let Q=2ᵗ, q=k/Q and N=qk. Deleting multiples of p in [1,N] hits every k-term progression: its difference is at most q<p and its first p terms cover every residue. Put u=⌊g/Q⌋. Write g=Qu+r with 1≤r<Q, since g is odd. As g²<p, we have qg/p=g/Q+g²/(Qp) and therefore ⌊N/p⌋=q+u holes.

To prove optimality suppose u≥1 and a hitting set of size at most q+u−1 exists. Add holes up to that size. Each block requires a hole, so at most u−1 blocks have two or more. The remaining singleton blocks have a consecutive run of length L≥(q−u+1)/u. As q/u≥k/g, we get L≥k/g−1≥√k. For d≤L, the same consecutive-block residue argument inside the run makes every adjacent singleton gap coprime to d. Every composite at most k has a prime divisor at most √k. Each gap in the run is consequently 1 or a prime, and is at most p. The offsets in the run then give (L−1)g≤k−1. However,

    g(q−2u+1) − (k−1)u = qr − 2ug + g + u > 0,

because qr≥k/Q and 2ug≤2g²/Q≤k/(2Q). This gives (L−1)g>k−1, a contradiction. When u=0 the disjoint length-k blocks already give the opposite bound.

More generally, for any candidate allowance h≥0 extra holes in [0,qk−1], with h<q, some consecutive run of singleton blocks has length L≥⌈(q−h)/(h+1)⌉. Thus (L−1)(k−P_L)≤k−1 is necessary, with P_L the largest integer at most k coprime to 1,…,L. This test also proves exact values beyond condition k≥4g². The [integer checker](check_dyadic_holes.py) independently enumerates small hitting patterns and applies this sharper run criterion to all 525 pairs 3≤a≤32, 1≤t≤a. All 525 attain the lower bound from deleting multiples of p. The small test considered 115,083 patterns in 50 separate (k,q) instances.

Related earlier work studies progression hitting sets as mixed van der Waerden numbers and uses residue windows for nearby lengths. See [Landman, Robertson and Culver, §3](https://arxiv.org/pdf/math/0507019) and [Korsky, §3](https://arxiv.org/html/2606.01780v1#S3). The Mersenne diagonal and the one-extra-hole result have been [checked in Lean 4.33.1 for the event definition](MersenneCriterion.lean). Their three axiom reports list propext, Classical.choice and Quot.sound. The proofs above are self-contained. No priority claim is made here.
