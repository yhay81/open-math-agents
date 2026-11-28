# Two infinite progression-free sets with many representations of every large sum

Fix k≥3. Put α(m)=rₖ(m)/m, where rₖ(m) is the interval extremal number. There exist two infinite k-term-progression-free sets E,F of nonnegative integers and constants c,C>0 such that, writing R(m)=#{(x,y)∈E×F : x+y=m},

    R(m) ≥ c m α(m)²                      for every sufficiently large m,
    c 2ʲ α(2ʲ)² ≤ R(2ʲ) ≤ C 2ʲ α(2ʲ)²    for every sufficiently large j.

Both bounds concern the same fixed pair of infinite sets. The upper bound also holds on any prescribed sequence of integers growing at least geometrically. The construction uses finite extremizers on smaller scales. It identifies an attainable representation count relative to the actual extremal density; it supplies no independent formula for that density.

No pair of progression-free sets can improve the lower order uniformly: summing R(m) over m in [M,2M] uses at most rₖ(2M+1)² pairs. Interval partition gives rₖ(2M+1)≤3rₖ(M). Thus some sum in every such interval has at most 9rₖ(M)²/M representations.

## Finite disjoint channels for random choices

For any fixed number of colors K there is a finite cyclic three-term-free set of residues T⊂Z/H partitioned into disjoint subsets T₁,…,T_K, each realizing every group element as a difference. To see this, take words of length b in base 37 using digits {0,1,3,7,17,24,25,28,29,35}. The cyclic digit set is three-term-free and every digit difference has at least two representations. Induction with the incoming carry gives the same freeness and at least 2ᵇ representations of each difference modulo H=37ᵇ. At nonzero difference these directed pairs contain a matching of at least 2ᵇ/3. Independently coloring the vertices therefore misses a specific color at a fixed difference with probability at most exp(−2ᵇ/(3K²)). Sum over KH tests and take b large. Each color is then nonempty and also realizes zero. [Digit proof and direct finite checks](PopularPairs.md)

Use residues T for E and −T for F. For each color fill its residue lanes using the same random subset of quotient coordinates. A progression in E or F must have constant low residue and lie in one lane. We only need to ensure freeness separately inside every quotient lane.

## Separate the scales inside each lane

At scale X=2ʲ let i range from 0 to 4 and put cᵢ=(1+i/4)/2. Use the integer interval

    Iᵢ(X) = [(cᵢ−1/8)X, (cᵢ+1/8)X] ∩ Z.

Use 40 colors indexed by (i, j mod 4, trial), with two independent trials. A lane of a given color uses only the indicated i and scales increasing by a factor 16. The union of all its earlier intervals is contained in [0,9X/128]. The current interval starts at or beyond 3X/8 and has diameter at most X/4. The gap is greater than both diameters. Any progression of at least three terms meeting both regions would need a spacing greater than either diameter, and so could contain at most two sites. This proves freeness across all scales by considering the largest occupied scale.

For each color and eligible scale X, choose a prime 4X<p<8X and a k-free extremizer S in [1,⌊p/4⌋]. The set S is cyclically k-free in Z/p: consecutive signed differences in that interval are uniquely determined by their residues, and a constant progression modulo p has zero step. Put an independent random invertible affine image of S on each of the E and F sides, restricted to Iᵢ(X). Independent choices are used at distinct scales and colors. Individual intervals are shorter than p, so cyclic freeness implies ordinary freeness in each. The inclusion probability β=|S|/p satisfies α(X)/8≤β≤Cα(X) by monotonicity and interval partition.

## Lower bound for all sums

For a target m write h=⌊m/H⌋, choose X≤h<2X, and choose i with |h/X−2cᵢ|≤1/8. In each of its two trial colors choose u∈T and v∈−T with u+v≡m mod H. Use representatives 0≤u,v<H. The required quotient sum n=(m−u−v)/H is h or h−1. At least X/8−3 integers a satisfy a,n−a∈Iᵢ(X).

For these a, the count Y of selected pairs has mean μ≥cXα(X)². Distinct sites of a uniformly random affine image in a prime group have joint inclusion probability s(s−1)/(p(p−1))≤(s/p)². The E and F images are independent, so different pair indicators have nonpositive covariance and Var Y≤μ. Interval partition gives α(X)≥α(m)/2 when X≤m, and X≥c_H m. The failure probability for both trials is consequently O_H((mα(m)²)⁻²). Behrend's lower bound implies α(m)≥m⁻ᵒ⁽¹⁾ for fixed k≥3. The sum of the failure probabilities over all positive m is finite. The first Borel–Cantelli lemma gives the asserted lower bound almost surely for every sufficiently large m. [Behrend's original proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

## Upper bound on dyadic sums for the same realization

If y≥m/2 is in an eligible interval of a lane then its scale is comparable to m up to fixed H-dependent factors. Hence its inclusion probability is at most C_H α(m), by interval partition and monotonicity. Deterministically E∩[0,m] and F∩[0,m] each contain at most rₖ(m+1)≤2rₖ(m) sites. Splitting each pair according to which endpoint is at least m/2 and using independence between E and F yields E[R(m)]≤C_H mα(m)².

Group the summands by the low residue of x; that of y is then fixed. Within a single group, distinct quotient coordinates on each side have independent or negatively correlated inclusion indicators. This follows from the two-point affine calculation inside one interval and the independence of different intervals. Coordinate values outside the permitted bands have indicator zero. The E and F sides are independent. Thus the variance within each group is at most its mean. Cauchy–Schwarz gives Var R(m)≤H E[R(m)] even if different residue groups use the same random images. Chebyshev bounds the probability that R(m)>2C_H mα(m)² by O_H(1/(mα(m)²)). At m=2ʲ these probabilities are summable. Another application of Borel–Cantelli proves the upper bound on the very same realization.

## All integer targets with two fixed pairs

Two independent realizations (E₁,F₁),(E₂,F₂) give the following uniform strengthening, with Rᵢ their respective representation counts:

    c mα(m)² ≤ min(R₁(m),R₂(m)) ≤ C mα(m)²    for every sufficiently large integer m.

Each realization almost surely already has the lower bound at all large m. For a given m, independence squares the O(1/(mα(m)²)) bound for exceeding the upper threshold. These squared probabilities are summable over **all** m. Thus two fixed pairs suffice for constant-factor bounds simultaneously at every integer. The single-pair upper argument also works on any prescribed sequence mⱼ≥j^(1+δ) for some δ>0.
