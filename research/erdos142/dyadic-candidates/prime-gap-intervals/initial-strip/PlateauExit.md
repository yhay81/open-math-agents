# Where the prime plateau ends

Let p be a sufficiently large prime and N=p(p−1)+s, with 1≤s≤p. Let f(N,p) denote the least number of points of [0,N) meeting every p-term arithmetic progression of positive integer difference. The construction with one complete column gives f≤p+s−1. There is an absolute constant c>0 such that

    f(p(p−1)+s,p) ≤ p+s−1 − floor(c s log p / p).

Consequently if s₀(p) is the first s for which rₚ(N) exceeds (p−1)², then

    c₁ p/(log p)^14 ≤ s₀(p) ≤ C p/log p.

In particular, log(p/s₀(p)) has order log log p, up to absolute constant factors. The lower bound uses local rigidity of progression-hitting sets. The upper bound below constructs a set after removing sites from its principal column. The order p/log p is sharp for the amount of supplementary support needed to compensate a missing column site. The location of the unrestricted transition within the displayed window remains open. [Lower bound and equality cases](DyadicColumn.md) · [Korsky’s square construction, Section 4](https://arxiv.org/html/2606.01780v2#S4)

## A family of common multiples

Fix δ=1/200, put η=3δ and let D consist of the positive differences smaller than p, together with p+1. The [divisibility lemma](DivisorPairs.md) gives a set V of at most A p/log p integers v, each coprime to p, with the following property. For every d in D there is some v divisible by d with v/d≤p^η. Add p+1 for the last difference. Every v is at most 2p^(1+η). The multiplicity of a residue in V is at most 3p^η. These constants work for all sufficiently large p. The order of |V| is best possible for a cover using such small multiples, since the product of two distinct primes in [p/2,p) exceeds 2p^(1+η).

## Giving every required multiple its own pair of columns

Set t=floor(c s log p/p). If t=0 use the complete column. Otherwise take c sufficiently small so that t|V|≤s/16. In particular s is at least a constant times p/log p. Take c₀=floor((s−1)/2), a mandatory residue modulo p, and write m=c₀. The 2m other mandatory residues c₀±r, 1≤r≤m, form m disjoint pairs. There are t copies of each v, one for each site to be deleted from the principal column. We claim that to every copy we can assign a distinct r≤m and an integer h in [1,H], where H=floor((p−1)/(2p^η)), such that hv is congruent to r or −r modulo p.

First, for any nonzero v the H+1 distinct residues 0,v,…,Hv have at least (H+1)/ceil(p/m) representatives in one of the consecutive intervals of length m partitioning [0,p). Subtract the first such representative in the ordering by index from all the others. The resulting nonzero differences have distinct residues of absolute least size at most m, and their indices lie in [1,H]. Identifying signs loses at most a factor of two. Every copy thus has at least c₁ Hs/p neighbors for an absolute c₁>0.

For larger sets we use the elementary multiplicative-character estimate on Fₚ*. For nonzero residues X,Y, the number of pairs (x,h) in X×[1,H] with xh in Y differs from H|X||Y|/(p−1) by at most C√p log p √(|X||Y|). Indeed, diagonalizing multiplication by [1,H] on the multiplicative characters gives this estimate by orthogonality and Cauchy–Schwarz. A nonprincipal character sum on [1,H] is at most C√p log p. For completeness, expand the interval by additive Fourier inversion: the nonzero additive Fourier coefficients of a nonprincipal multiplicative character all have absolute value √p (squaring the Gauss sum and substituting x=uy gives p); the sum over frequencies of the absolute values of the unnormalized interval coefficients is O(p log p) by the geometric-series bound. The zero-frequency term for the character vanishes.

To check Hall's criterion, a nonempty set of at most c₁Hs/p copies already has that many neighbors. Suppose a larger set W fails the criterion. At least m−t|V|≥s/4 residues in [1,m] are unused by its entire neighborhood. Call this set Y, and let X be the distinct nonzero residues of the labels of W. Each residue labels at most 3t p^η copies, so

    |X||Y| ≫ H s²/(p t p^η).

There are no pairs counted by the preceding character estimate. This implies |X||Y| ≪ p³(log p)²/H². The displayed lower estimate is larger for sufficiently large p. Indeed H is comparable to p^(1−η), s≫p/log p, and t≤c log p, so the lower bound is ≫p^(2−2η)/(log p)³ while the upper bound is O(p^(1+2η)(log p)²). This contradiction proves the matching.

## Meeting all progressions

In [0,N), each column with residue below s has p sites. All other columns have p−1. Keep all sites of the column c₀ except any t distinct sites x. For the copy of v assigned to a deleted x, take the two sites x±hv, one in each of its matched columns. Whenever one is outside [0,N), choose any site of that same column instead. In every remaining mandatory column take one arbitrary site. The set contains p−t+s−1 points.

Every progression of difference p occupies one whole mandatory column, including at least one retained site in the principal column. All other possible differences belong to D, since (N−1)/(p−1)≤p+1. Such a progression meets the principal residue exactly once. If it meets a deleted site x, at least (p−1)/2 of its steps lie on one side of x. Choose v for its difference d. The integer h(v/d) lies between 1 and (p−1)/2. On the longer side, the point x±hv is therefore in the progression and inside the interval. It was included by construction. This proves the bound for all 1≤s≤p.

Finally, if a hitting set omits a site x of any specified column, each prime difference ℓ in [p/4,p/3] gives a p-term progression from x on its longer side. Its only point in that column is x. Each supplementary site hits at most two of these progressions, since three such prime factors of its distance from x would have product larger than p². The prime number theorem gives Ω(p/log p) required supplementary sites, matching the one-deletion construction up to an absolute factor.

The [standalone integer check](check_exit.py) tests seven explicit examples, including p=127, s=40 and p=251, s=78. It verifies every possible difference directly on the whole interval. These finite witnesses use one missing site at the very first position.
