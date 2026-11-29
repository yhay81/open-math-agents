# Exact triple counts in large sets avoiding a longer progression

For a finite set S of integers let T(S) count unordered nonconstant three-term arithmetic progressions. Write rₖ(N) for the largest size of a set in [0,N) without a nonconstant k-term progression. For 3≤a≤N let

    H(a) = T([0,N)) · a(a−1)(a−2)/(N(N−1)(N−2)).

This is the exact expectation of T for a uniformly chosen a-element subset. Fix k≥4 and write D=log(N/rₖ(N)). For every sufficiently large integer N there is a k-free set Z⊂[0,N) and an integer a₀<|Z| with

    |Z| ≥ 3rₖ(N)/4097,           a₀ ≥ rₖ(N) exp(−C√(1+D)).

For every integer 3≤a≤a₀, **both** floor H(a) and ceil H(a) occur as T(A) for some a-element A⊂Z. For a≥N^(1/4), every integer from floor(H(a)/2) through ceil(2H(a)) occurs. At a=a₀ the relative error from the nearest integer is at most O(N/a₀³)=N^(−2+o(1)). All the sets in this statement extend inside the same k-free set. The construction applies to ordinary positive-step progressions, with no cyclic endpoint identification.

## A rich and a poor set in the first eighth of the interval

For every L and every three sets of the form B, 6L+B, 12L+s+B with B⊂[0,L) and |s|≤2L−2, a progression of four or more points must lie within one copy. Its step would otherwise exceed L when crossing a gap, allowing at most one point per copy. Choose −s as the most common value of x+z−2y on B³. The union has at least |B|³/(4L−3) transverse triples. This is the separated-copy construction of Fox and Pohoata, using the single most frequent shift. [Fox and Pohoata, Section 2](https://arxiv.org/pdf/1908.09905#page=6)

Take L=floor(N/4096) and an extremal k-free B⊂[0,L). Partition [0,N) into at most 4097 intervals of length at most L: after 4096 full blocks the remainder is at most 4095≤L for all sufficiently large N. Its selected union X has m=3|B|≥3rₖ(N)/4097 and fits inside [0,N/8). Using T([0,N))≤N²/4 and (m)₃/(N)₃≤(m/N)³ gives T(X)>100H(m). Indeed the ratio is at least N/(27L)>150. Here (s)₃=s(s−1)(s−2).

We recall the thinning calculation to specify the margin below the mean. Set β=m/N, R=ceil(β⁻²), q=2R+1 and w=1/(2q). Take an ordinary three-free subset of [0,R) of size r₃(R). Around the normalized labels z/q on the circle use open arcs of width w; their union has measure μ=w r₃(R). Select x∈X when u+xθ belongs to the arcs, for independent Haar-uniform u,θ. Any two tests on distinct integers are independent by surjectivity of the corresponding two-dimensional torus homomorphism. For a triple, its labels must satisfy the midpoint equation mod q, since the three angular errors have second difference strictly smaller than 2w=1/q. The labels lie in [0,R), so the congruence is an ordinary equality and all are equal. In one arc the admissible pair of first and middle points has area w²/2, by integrating (w−2|d|)₊ in their difference d. No wrap-back to this same arc is possible since 2w<1−w. Thus a triple survives with probability μw/2.

For the resulting Y, Var|Y|≤μm and E T(Y)≤μw m². Behrend gives μ≥exp(−C√(1+log R)) and m=N^(1−o(1)), while Szemerédi implies β→0 for fixed k. Hence μm→∞ and w/(μ²β)→0. The size failure |Y|<μm/2 has probability ≤4/(μm). On the size-success event H(|Y|)≥cμ³m³/N uniformly for large N. Markov applied to the last deterministic threshold divided by 100 shows that both size success and T(Y)<H(|Y|)/100 hold for some Y. Set a₀=|Y|. We have a₀<m, and β≥3 exp(−D)/4097 proves the displayed size inequality. The Behrend estimate used here is the classical existence of an ordinary three-free set of size at least n exp(−C√log n). [Behrend and subsequent quantitative refinements](https://arxiv.org/abs/2406.12290)

For 3≤v≤a₀, take uniformly random v-subsets of Y and X separately. The expected induced count is T(S)(v)₃/(|S|)₃ in either parent S, so their ratios to H(v) are unchanged. There are v-subsets S₋,S₊⊂X with T(S₋)<H(v)/100 and T(S₊)>100H(v). They are connected by single exchanges in X. Each exchange changes T by at most 3(v−1)/2: a fixed point belongs to at most v−1 triples as an endpoint, using the distinct middle points, and at most (v−1)/2 as the middle, using disjoint endpoint pairs.

## A fixed-size auxiliary set that fills an interval of integer counts

Choose a sufficiently large absolute constant K and let ℓ=floor(exp(K√log N)). Use the separated-copy construction at length L′=floor(ℓ/32), with a three-free B′⊂[0,L′) of size b=r₃(L′). Its union Q⊂[0,ℓ) is four-free, contains P₀=B′ of size b and zero triples, and has at least b³/(4L′−3) triples on 3b sites. A uniform b-sample from Q therefore supplies a fixed P₁⊂Q, |P₁|=b, whose triple count W is bounded below by a constant times b³/ℓ. As N→∞,

    b ≤ ℓ,    ℓ² exp(−C′√log ℓ) ≤ W ≤ ℓ²,    b/W→0.

Constants absorb the floor in L′ and the fixed sampling ratio. A second four-free cell Q′={0,1,2,4} supplies size-three options {0,1,4} and {0,1,2}, worth 0 and 1 triple respectively.

Let d₀=floor(N/(64ℓ)), and take a three-free label set D₀⊂[0,d₀) of size r₃(d₀). Cells are translated by 4ℓz for distinct z∈D₀. In a triple of sites the second difference of the local coordinates has absolute value ≤2(ℓ−1)<4ℓ. Thus its label coordinates form a three-term progression and must be equal. All triples are internal to one cell. This also forces every longer progression into one cell, by applying the triple property successively. The full union of arbitrary copies of Q, Q′ and single sites is four-free.

Reserve ceil(2a₀/W) copies of Q, W−1 copies of Q′ and ceil(N^(1/4)) single-site cells on distinct labels. The labels suffice: r₃(d₀)≥(N/ℓ)exp(−C₁√log N) for all large N, and

    W r₃(d₀)/N ≥ ℓ exp(−C′√log ℓ−C₁√log N) → ∞

on taking K>C₁+1. Also W=N^o(1) and r₃(d₀)=N^(1−o(1)). Translate the whole reserved family by floor(N/2). Its width is less than N/8; X and the reserved family lie in two intervals of this width separated by more than N/8. An ordinary triple cannot cross between them: two terms would be in one interval and the step across the gap would exceed that interval's width. Their union Z is k-free and contains X, with a₀<|X|.

For a≥N^(1/4) use h=ceil(2a/W) of the reserved Q cells and all W−1 cells Q′, leaving unused cells empty. Each Q option has b sites and each Q′ option has three. Their fixed total size is

    g=hb+3(W−1) ≤ 2a·b/W+b+3W = o(a),

uniformly over these a. Independently choosing the high option in i large cells and the unit option in j small cells gives exactly iW+j triples. For 0≤i≤h and 0≤j<W this fills every integer from 0 to hW+W−1, without changing g.

## Filling between the two sampled counts

Set v=a−g. For all N in the theorem large enough, 3≤v≤a₀ and H(v)/H(a)=(v)₃/(a)₃→1 uniformly for N^(1/4)≤a≤a₀. Traverse the exchange path in X from S₋ to S₊ at size v. At every visited S, adjoining the reserved options realizes the entire integer interval [T(S),T(S)+hW+W−1] at size a. Neighbouring intervals overlap because the exchange changes the integral count by at most 3(v−1)/2 and hW≥2a. Their union contains all integers from T(S₋) to T(S₊), including floor(H(a)/2) through ceil(2H(a)). This remains true when the lower floor is zero, since T(S₋) is integral and strictly smaller than H(a)/2.

For 3≤a<N^(1/4), one has 0<H(a)≤a³/(4N)<1. Use one Q′ cell in either state along with a−3 of the reserved isolated singletons. These choices give exactly 0 and 1 triples at the same size. This proves the claims for every size.

For the directed count U(A)=a+2T(A), include the constant triples. When a/√N→∞, both H(a) and ((a/N)³U([0,N))−a)/2 are asymptotic to a³/(4N). Therefore the attainable integer interval includes the two integers bracketing the latter target. One may attain the nearest integer of parity a to the independent-density benchmark (a/N)³U([0,N)), with absolute error at most 1. This applies at a=a₀ and gives relative error O(N/a₀³).

For any positive integer N below the asymptotic threshold, a singleton always has exactly the uniform single-site triple count zero and is k-free. With a=0 the empty set gives the same equality, including when N=0. These statements require no asymptotic size guarantee at small N.

## Finite checks

At N=128 a common four-free 30-element set realizes both integers bracketing the exact mean at every size 3 through 25. For a=25 the mean is 3450/127 and every integer from 15 through 28 occurs. The verifier enumerates the small cells and takes exact sums of their possible counts. The Lean files verify the fixed-size mean and the intermediate-value argument for exchanges. The thinning and the adjustable-cell construction above are paper proofs. [Finite verifier](check_finite.py) · [Fixed-size mean](FixedSizeMean.lean) · [Single exchanges](TripleBalance.lean)

[Integer correction in Lean](ExactFilling.lean) · [Simultaneous local pattern counts](LocalPatterns.md)

## Lean components of the first-crossing reduction

The parent reduction separates the existence of a large set at the rounded mean from the remaining upper estimate for sets at that mean. Its target refers to the exact fixed-size expectation for three-element edges. [Official reduction #60558](https://github.com/lefttosolve2/open-math-agents/pull/60558)

The following local components have been checked with Lean 4.33.1. The three-copy construction and fixed-size sampling use ordinary positive differences. The adjustable-cell construction gives all integer counts in a continuous range at one cardinality. The mean theorem combines the two sampling endpoints, the exchange bound and those cells. [Three copies](ThreeCopies.lean) · [Sampled triple pairs](SampleTriplePairs.lean) · [Fixed-size endpoints](LocalSamples.lean) · [Adjustable cells](TripleCells.lean) · [Mean from two hosts](MeanFromCells.lean) · [Exchange bound](SharpExchange.lean) · [Count conversion](StartStep.lean) · [Official predicate adapter](OfficialBridge.lean)

The prime-field affine filter gives a weighted lower bound for retained sites minus a multiple of their triples. A thickened three-free set supplies an explicit filter whose directed triple count is at most the number of labels times the squared width. [Affine averaging](AffineThinning.lean) · [Thickened filter](BlockMask.lean)

The local fixed-cardinality rich cell and the combined finite rounding theorem now take the two parent sets directly. The ordinary low-triple filter bounds both the number of retained sites and their triple count. [Rich cell](RichCell.lean) · [From sampled parents to a rounded count](NearFromSamples.lean) · [Ordinary affine bound](NatThinning.lean)
