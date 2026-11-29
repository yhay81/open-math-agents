# A rectangular extension of Korsky's progression-hitting lower bound

Let f(N,k) be the least number of integers in [0,N) hitting all increasing k-term arithmetic progressions. Let p be the largest prime at most k, let 1≤s≤p, and write X=s²/k. There are absolute constants k₀ and X₀ such that for all k≥k₀ and X≥X₀,

    f(p(k−1)+s,k) ≥ p + X exp(−6√log X).

Here and throughout, log denotes the natural logarithm. In particular, for every fixed θ>0 and ε>0, if θp≤s≤p, then f(p(k−1)+s,k) ≥ p+k^(1−ε) for all sufficiently large k. The transition bound gives a growing excess throughout s/√k→∞. No prime-gap or factorization hypothesis on the integer k is imposed. At the preceding length p(k−1), a single residue class modulo p, with k−1 elements, hits every progression.

The proof uses Samuel Korsky's local rigidity of long runs of singleton blocks and his joining argument for the square f(n²,n). The distinct features here are the rectangular boundary, a separate run threshold and growth factor, a capped final stage, and the treatment of the remaining slopes by the residue classes that the rectangle actually has to hit. The cited original gives a stronger square result than the older square-root excess of Truss. [Korsky, arXiv:2606.01780v2, Lemmas 2.1–2.2 and Section 3](https://arxiv.org/html/2606.01780v2)

## Parameters and blocks

Write N=p(k−1)+s. Suppose a hitting set A has size h<p+X exp(−6u), where u=√log X. Put λ=h−p+2. The interval contains at least p−1 disjoint ordinary k-blocks, hence λ≥1. Set

    R = ceil((k/s) exp(2u)),    G = ceil(exp(2u)),    L = ceil(4k/R).

All implied constants below are absolute. Take X₀ sufficiently large. Since X exp(−6u) tends to infinity, λ≪X exp(−6u). The relations

    GRλ+k/R ≪ s exp(−2u),    R/s ≪ exp(2u)/X,
    R/√k ≪ exp(2u)/√X,       L/√k ≫ √X exp(−2u)

hold uniformly. They give R≤L, λ=o(k/R), R=o(s) and L≫√k as X→∞. Moreover X≤k and the function (log k−x)/2+2√x is decreasing for x≥16. Substitution of x=log X therefore shows that R≥exp(2√log k), exceeding the absolute threshold for local rigidity. We also have p>k/2 and N≤pk≤k².

For any positive integer d used below, take each residue modulo d separately, list its sites in increasing order, and partition this *coordinate list* into full consecutive blocks of k terms and a final segment of at most k−1 terms. Every full block is a k-term progression in the original interval and is hit. There are more than N/k−d≥p−1−d full blocks in total. If one point is reserved in each full block, at most λ+d points are left over. Consequently the total number of nonsingleton full blocks is at most λ+d, and the total number of points in nonsingleton or terminal blocks is at most 2(λ+d). The terminal block in a residue is always last. A run is a maximal sequence of singleton full blocks in one coordinate list. There are at most λ+2d runs. Runs of fewer than R blocks, together with the nonsingleton and terminal points, contain O(R(λ+d)) points.

Korsky's Lemma 2.2 applies on each such coordinate list to any run of length at least R. Its proof only uses the local run properties. In particular, a consecutive group of j singleton blocks partitions into j progressions of k terms of coordinate step j, which are original progressions of step dj and therefore are all hit. Adjacent selected coordinates differ by at most k. These are the inputs of the original interpolation and affine-rigidity proof. The run has constant **coordinate** difference e, with

    k−2k/R ≤ e ≤ k.

Its **original integer** difference is de. Ordinary runs use d=1. Every ordinary slope e so obtained is odd, since the two points in a pair of singleton blocks fill both coordinate residues modulo 2.

## Growing pieces

Start with the long ordinary runs as pieces, losing O(Rλ) points. A piece is a set of retained points assigned to one affine progression b+eℤ. Its interval is the closed interval from its least to its greatest point. Distinct piece intervals are disjoint and ordered. Joining consecutive pieces with the same progression preserves this property, even if some intervening nonretained points fall in the joined interval.

At any stage let M be the minimum permitted piece size, starting at R. Let J be the total number of points of A outside the retained pieces. Suppose M<L and put M'=min(GM,L). We show that imposing the new size M' gives

    J_new ≤ 9J + O(GRλ+k/R).

First count absent positions of the *assigned progression*, regardless of whether they belong to A. For a piece of size mᵢ let nᵢ denote the total number of assigned-progression positions between its endpoints. The containing interval has diameter eᵢ(nᵢ−1). There are at most 2k/M pieces. Using eᵢ≥k−2k/R and the disjoint intervals gives

    Σ nᵢ ≤ N/(k−2k/R)+2k/M ≤ p+O(k/R).

As Σ mᵢ=h−J, the total number of absent positions is at most J+O(k/R). This uses N≤pk, and has no error proportional to the prime gap k−p.

Next take d equal to the largest power of two at most M/R. Then M/(2R)<d≤M/R, including d=1 when M=R. The odd slopes eᵢ of the pieces are coprime to d. Coordinate runs modulo d of length at least R have integer step df, where k−2k/R≤f≤k. A point of a piece is matched if it lies in a long run with f=eᵢ. Such a run lies on the assigned progression of the piece since it contains the matched point and has step deᵢ.

Short runs, nonsingleton blocks and terminal segments cost O(R(λ+d)) possible unmatched points. In an intersection with a long run where f≠eᵢ, common points are separated by at least

    lcm(eᵢ,df) = deᵢf/gcd(eᵢ,f) ≥ dkR/8,

using gcd(eᵢ,f)≤|eᵢ−f|≤2k/R. For each residue, piece intervals and long-run intervals form two ordered disjoint families. Their nonempty intersections are at most the sum of the sizes of the two families. Across residues this gives O(dk/M+λ+d) intersections. Their total length is at most dN. Thus the total unmatched mass is

    O(R(λ+d)+dk/M+λ+d+k/R) = O(Rλ+k/R).

Here Rd≤M≤L, dk/M≤k/R and L=O(k/R).

Discard any piece in which the number of absent positions plus unmatched points is at least mᵢ/8. Their total mass is at most 8J+O(Rλ+k/R). Within a surviving piece each residue modulo d occurs at least floor(nᵢ/d)≥mᵢ/(2d) times on its assigned progression. Hence this piece has matched representatives in at least 3d/4 residues. Choose one representative in each such residue for each piece and keep the same choice for both its neighbors. Two adjacent surviving pieces with different assigned progressions share at least d/2 representative residues. In each shared residue the representatives lie in distinct singleton runs. A nonsingleton full block must separate them, since a terminal block never lies between two full blocks. The intervals between representatives for successive adjacent pairs have disjoint interiors in a given residue. The separating block can therefore be charged at most once. At most 2λ/d+2 adjacent pairs have different assigned progressions.

Join consecutive pieces with identical assigned progressions. There are at most 2λ/d+3 groups. Discard groups of size less than M'. This last operation loses at most

    (2λ/d+3)M' ≤ 4GRλ+3L.

This proves the recurrence with an absolute implied constant. The ratio L/R is at most 6X because R≥k/s and L≤4k/R+1. At most 1+ceil(log(6X)/log G) stages are needed, which is ≤u/2+3 when X is large. The accumulated factor from the recurrence is O(9^(u/2))=O(exp(1.10u)), including the geometric sum of the errors. Thus

    J ≪ exp(1.10u)(GRλ+k/R) ≪ s exp(−0.90u).

This is o(s) uniformly as X→∞ and below any fixed fraction of s once the absolute X₀ is large enough. The cap M'≤L controls the final step.

## The final slopes

Each retained piece has m≥L points on an assigned progression of integer difference e∈[k−2k/R,k].

* If e<p, then N≥k(p−1)≥ke, so all e residue classes contain a k-term progression. Any fixed class contains at most h−e+1 points of A. This is at most λ+2k/R<L for large k, excluding this slope.
* If e>p, then e is composite. Choose a prime factor q≤√k. All points of the piece fall in one residue modulo q. Its containing interval has at least (m−1)e+1 sites and contains at least floor(((m−1)e+1)/(qk)) disjoint intervals of qk sites. In each such interval, q disjoint k-term progressions of step q force at least q−1 points of A outside the piece's residue. Those points are outside all retained pieces by disjointness of the piece intervals. Uniformly m≥L≫√k and e/k→1, so the number of forced outside points is at least m/4. For example, once e≥3k/4 and m≥8q+4, the integer part is at least m/(2q), and q−1≥q/2. Summing over disjoint intervals shows that the total retained mass with slope e>p is at most 4J.
* The remaining pieces have e=p and occupy at most h/L=O(R) distinct residues modulo p. The other two classes of points consist of at most 5J points, comprising the discarded points and the retained points with e>p.

But the s distinct residue classes 0,…,s−1 each contain a k-term progression of step p starting in that class. Therefore

    s ≤ O(R)+5J = o(s).

This contradiction proves the bound. The composite-slope count explains why no additional hypothesis concerning the factorization of k or the nearby composite numbers is needed.

## A one-term change on a dyadic interval

Let j≥5 be odd and suppose p=2^j−1 is prime. Set N=2^(2j)=(p+1)². The integers p+1, p+2 and p+3 are composite. Indeed p+1 and p+3 are even and p+2=2^j+1 is divisible by 3. Thus p is the preceding prime for both progression lengths below.

For k=p+3 we have g=3, D=3 and p≥31≥2Dg. The exact endpoint theorem from the accompanying prime-gap note applies since N=p(k−1)+1. It gives

    f(N,p+3) = k−2 = p+1 = 2^j.

For k'=p+2, we have N=pk'+1. Apply this note's theorem at s=p and use monotonicity from pk' to N. With X=p²/(p+2), every sufficiently large p of this form satisfies

    f(N,p+2)−f(N,p+3) ≥ X exp(−6√log X)−1.

Thus shortening the progression by one at the same dyadic interval changes the minimum number of holes by at least p^(1−o(1)) along any unbounded sequence of these primes. The statement makes no assumption about the existence of infinitely many Mersenne primes.

## An adjacent-length jump on every sufficiently large interval

Write p(m) for the largest prime at most m. Given a sufficiently large integer N, define K to be the first integer m≥2 such that p(m)(m−1)≥N. Then one of the two indices j=K−2,K−1 satisfies

    r_{j+1}(N)−r_j(N) ≥ (1/2−o(1)) √N exp(−3√(2 log N)).

This applies in particular to every sufficiently large power of two N. The adjacent index may depend on N.

Indeed, put k=K−2 and p=p(k). By minimality,

    N > p(K−1)(K−2) ≥ pk.

Applying the rectangle theorem at length pk (s=p) and then using monotonicity gives f(N,k)≥p+X exp(−6√log X), with X=p²/k. At length K every progression has step strictly smaller than P=p(K), since N≤P(K−1). Its first P terms visit all residues modulo P. The least populated residue class is a hitting set of size floor(N/P)≤K−1. Consequently

    f(N,k)−f(N,K) ≥ X exp(−6√log X)−(k−p)−1.

The prime-gap theorem of Baker, Harman and Pintz gives m−p(m)=O(m^0.525). The defining upper and lower inequalities for K imply K∼√N, so X∼k∼√N and k−p=o(X exp(−6√log X)). Splitting the two-step difference into its two adjacent differences and using r_j(N)=N−f(N,j) proves the claim. [Baker, Harman and Pintz, The Difference Between Consecutive Primes, II, Theorem 1](https://doi.org/10.1112/plms/83.3.532)

There is also an explicit choice of the adjacent index using only N and primes, with a larger constant in the exponent. Set u=K−1, P=p(u),

    b=N−P(u−1)>0,       θ=(u/4) exp(−6√log u).

Choose j=u−1 if b≤θ, and j=u otherwise. Then

    r_{j+1}(N)−r_j(N) ≥ (1/16−o(1)) √N exp(−9√(2 log N)).

For b≤θ we have b≤u−1 for all large u, so the maximum step of a u-term progression is at most P. One P residue class hits every progression of smaller step, while the at most b progressions of step P can be hit by adding their starting points. Thus f(N,u)≤ceil(N/P)+b≤u+b, since b≤P. The rectangular lower bound for u−1 from the preceding paragraph exceeds this by at least (3/4−o(1))u exp(−6√log u).

If b>θ, put s'=min(b,P). At N'=P(u−1)+s'≤N the rectangular bound gives X'=(s')²/u≥(u/16)exp(−12√log u). Since X'≤u, its additive term is at least (u/16)exp(−18√log u). The prime gap u−P is negligible compared to this term, and f(N,u+1)≤u. Finally u∼√N. This determines an index without knowing either extremal value.
