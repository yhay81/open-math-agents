# Sharp uniform pair counts for every fixed progression length at least five

Let rₖ(N) be the largest size of a k-term-progression-free subset of [1,N]. For k≥5 and sufficiently large N there is a single k-term-progression-free A⊂[1,N] such that **every** integer shift 1≤h≤N/8 has at least c rₖ(N)²/N starts x with x,x+h∈A. Conversely every such A has some shift in this range with at most C rₖ(N)²/N starts. Both constants can be absolute. At N=2ʲ the upper and lower bounds for this extremal minimum agree up to constants, including the entire density factor. The growth of rₖ(2ʲ) itself remains open.

## Four colors from one quadratic

Take a sufficiently large prime p. The color j∈{0,1,5,6} is available at x∈Fₚ if the circle distance between the least residue of x² divided by p and j/25 is less than 1/400. The four arcs are disjoint. In any progression the third difference of the four consecutive quadratic values vanishes modulo one. Rounding to centers introduces error less than 8/400<1/25. The four consecutive color labels therefore satisfy a−3b+3c−d=0 modulo 25.

The nonzero differences of the four centers in Z/25 are ±1, ±4, ±5, ±6. None is three times another, and 3 is invertible. Thus a=d and b=c. Two consecutive four-term windows in a five-term progression force all five colors equal. Sliding the window gives the assertion for all k≥5. In particular one may take an arbitrary k-free subset inside **each** color class and form their union. The proof of this step works for every positive modulus and every quadratic polynomial. [Lean proof of rounding, color uniqueness and the free union](QuadraticColor.lean)

## Every nonzero shift sees both prescribed color pairs

For each center j let tⱼ be the nearest integer to jp/25, w=⌊p/800⌋, and B={0,…,w−1}. The triangular weight
    fⱼ(z)=|B∩(B+z−tⱼ)|/w
is at most 1 and its support lies inside the arc for color j in value coordinates. It has normalized mean w/p. Its normalized Fourier coefficients have absolute sum exactly one: up to a phase they are p/w times the squares of the magnitudes of the normalized Fourier coefficients of 1_B, and Parseval gives the assertion.

For h≠0, expand both weights in the sum over x of fᵢ(x²) fⱼ((x+h)²). Each nonconstant frequency pair contributes an exponential sum of size at most √p. Indeed the phase is (a+b)x²+2bhx+bh². A nonzero quadratic coefficient gives a complete Gauss sum of magnitude √p, by squaring and summing first in x at each displacement. If the quadratic coefficient cancels then the remaining linear coefficient is nonzero, giving zero. The zero frequency contributes p(w/p)². The Fourier absolute-sum bounds give a total error at most √p. Hence, for all sufficiently large p and **every** h≠0,
    |{x : x in color i, x+h in color j}| ≥ c₀p.
This holds in particular for the ordered color pairs (0,1) and (5,6). No statistical assumption on the prime or on the input set enters this estimate.

## Place four independent near-extremal sets

Let S⊂Fₚ be cyclically k-term-progression-free and write α=s/p for s=|S|. For each color j independently choose a uniform invertible affine map gⱼ of Fₚ. Include x if it has color j and gⱼ(x)∈S. The resulting U is cyclically k-free by color rigidity.

Fix h≠0 and one of the two ordered pairs. Its allowed starts form a deterministic set E of at least c₀p points. For every x∈E the probability of keeping both points is α². For x≠y the joint probability that one map keeps its two distinct inputs is s(s−1)/(p(p−1))≤α². Independence of the maps gives nonpositive covariance between the two successful-start indicators. The count X therefore has mean |E|α² and variance at most its mean. Chebyshev gives failure probability at most 4/(c₀pα²) for reaching c₀pα²/2. The two pairs of colors use disjoint maps, so their failures are independent for each h. The probability of losing at any of the p−1 shifts is at most 16/(c₀²pα⁴). This is less than one whenever pα⁴ is sufficiently large. In particular one fixed U works for all shifts, and shift zero has at least that many points as well.

## Interval transfer and the upper bound

Choose a prime between ⌊N/4⌋ and 2⌊N/4⌋. Take S to be an extremizer from an interval of length ⌊p/4⌋ inside Fₚ. Consecutive integer differences have absolute value less than p/4, so a cyclic progression inside this short interval is an ordinary progression. Partitioning [1,N] into such intervals gives s/p≥c rₖ(N)/N. Behrend's three-term construction gives s/p≥exp(−C√log p), so the probability condition holds. Use two consecutive periods of U in [1,2p]⊂[1,N]. A progression in these periods projects to a progression in U, so its step must be a multiple of p. A nonzero such step cannot fit three points. Each cyclic pair with 1≤h≤N/8 lifts with its first point in the first period. This proves the lower bound.

The sum of all tested shift counts is at most |A|², and there are ⌊N/8⌋ shifts. This gives the upper bound for the same minimum statistic. In particular the proof also produces a positive constant times rₖ(N) points: summing the lower bound over all shifts gives |A|²≥c′rₖ(N)².

## Finite checks

At p=1,000,003, direct integer enumeration gave color class sizes 5,001, 5,002, 4,990 and 5,106. Across every one of the 1,000,002 nonzero shifts, the minimum number of allowed starts was 5 for each designated color pair, with respective maxima 58 and 57. Of 256 four-color words, 16 satisfy the required relation. Of 1,024 five-color words, only the four constant ones satisfy both relations. The computation checks the finite ingredients; the Fourier and variance estimates give the theorem at every sufficiently large scale. [C++20 verifier](check_quadratic_gates.cpp)

Three-term and four-term progression avoidance still have a small loss in the general uniform lower bound proved here. In particular a four-letter palindrome of colors can occur in the quadratic model. [Four-term construction and verified event child](official-h1/README.md) · [Uniform counts for larger prescribed patterns](PolynomialPatterns.md)

## Endpoint bands and parallel triples

The interval construction with 65,537 residue classes now has **no loss at the small shifts for k≥5**. For every sufficiently large N there is one k-free A⊂[0,N−1] of size at least c rₖ(N). For each 1≤d≤N−C there are at least c rₖ(N−d)²/(N−d) pairwise disjoint configurations
    {x, x+s, x+2s, x+d, x+d+s, x+d+2s}
at one spacing 1≤s≤4, which may depend on d. The constants may be fixed for each k. For example on a dyadic endpoint band L≤N−d≤2L with L≤N/2, the optimal guaranteed order is rₖ(L)²/L, above and below. This includes N=2ʲ and L=2ⁱ.

Use the construction in the linked interval proof with η=1/2. All low residue masks there avoid four-term progressions, hence also k-term progressions. Each high-coordinate lane need only be k-free: a k-term progression in the assembled set has a constant low residue, so must project to a k-term progression in that lane. Use extremal k-free inputs instead of four-free ones at every prime fiber, including the independent reflected endpoint trials and the spare extremal lane. In the small-shift part substitute the cyclic set U from the four colors above. Its minimum pair count is now c M(rₖ(N)/N)². The same complete ruler, with arbitrarily large fixed diameter, handles every quotient carry and gives disjoint parallel triples. For d≤N/2 the quantities (N−d) and N are comparable; so are rₖ(N−d) and rₖ(N) by partitioning. For larger d the reflected endpoint trials already give the stated local lower bound.

In the band L≤N−d≤2L, the ordinary pairs counted join two endpoint intervals of length at most 2L+1. There are at most rₖ(2L+1)² pairs in total across the band, hence some shift has at most C rₖ(L)²/L, also an upper bound for the number of configurations. [Residue templates, the carry ruler, endpoint trials and upper bound](NearlyAllShifts.md)

The affine mean, covariance bound, independent two-trial estimate and implication from uniform color intersections to all difference counts have now been checked in Lean. The standalone certificate below now includes the Fourier estimate and the interval transfer. [Finite probability proof](QuadraticAffineTrials.lean)


## Fully checked half-interval theorem

A single absolute $N_0$ works for every $k\ge5$. At every $N\ge N_0$ there exists a $k$-progression-free $A\subset[1,N]$ of size at least $r_k(N)/32000$ with
$$|A\cap(A-h)|\ge \frac{r_k(N)^2}{1{,}024{,}000{,}000N}\quad(0\le h\le\lfloor N/2\rfloor).$$
Every $k$-free subset has some $1\le h\le\lfloor N/2\rfloor$ with count at most $r_k(N)^2/N$. The Lean theorem is `Erdos142QuadraticInterval.sharp_one`. Its 1,512-line source imports only the formal problem definition and Mathlib, and credits the upstream interval lemmas. A full kernel check with warnings treated as errors passed. The ten audited declarations (including the final theorem) use only propext, Classical.choice and Quot.sound. This source proves the pair bound in the displayed range. The parallel-triple endpoint result uses the separate interval argument above. [Standalone Lean proof](QuadraticPopularDifferences.lean)
