# The first two lengths above the prime-progression boundary

Write Tₖ(N) for the minimum number of holes hitting every k-term increasing arithmetic progression in [1,N], so that rₖ(N)=N−Tₖ(N). Let k be composite, p its largest prime at most k, and g=k−p≥2. Define D as the maximum of the least prime factors of the integers in (p,k]. Assume p≥2Dg. Then D≥3, since p and p+2 are odd and p+2 is composite.

The following statements use the lower bound from the prime-gap interval theorem

> For every integer i≥D+1, the first ip+2g sites require at least i holes.

The boundary argument only needs this bound for i≤k−2, so that these interval lengths are at most p(k−1). For completeness, the end of this note gives the short induction proving the bound.

## Above p(k−1)

For N=p(k−1)+s the following holds.

| s | Tₖ(N) |
|---|---|
| 1 | k−2 |
| 2 | k−1 |
| 2≤s≤2g−1 | k−1≤Tₖ(N)≤k+s−3 |

In particular the old formula Tₖ(N)=⌊(N−2g)/p⌋ stops at s=1. The existence of progressions with step p forces the new obstruction.

**Construction.** Put t=k−2 and c=min(s,g). Start with the t holes p+c,2p+c,…,tp+c. The first lies at most k, and the final unhit suffix has length p+s−c≤k−1. For any d<p, the first d holes represent every residue modulo d and lie within the first kd sites. The final d holes represent every residue modulo d and lie within the final kd sites. Successive holes within each residue are dp≤dk apart. Thus all such progressions are hit. We have t≥p and N<(p+1)(k−1)+1, so there are no larger steps than p. Exactly the s progressions with step p start at 1,…,s. The construction already hits the one starting at c. Add the s−1 other starting points. This proves the upper bounds, including the two claimed constructions. The lower bound Tₖ(N)≥k−2 for s=1 follows from the prefix of length (k−2)p+2g.

**Obstruction.** Suppose 2≤s≤2g−1 and a set of t=k−2 holes suffices. Any smaller hitting set can be filled to size t. Write H=t+1=k−1, let x₁<⋯<xₜ be its holes, and adjoin x₀=0 and x_H=N+1. Consecutive gaps are at most k. For 1≤i≤D, disjoint k-blocks give xᵢ≤ik. For D<i<H, the prefix bound gives xᵢ≤ip+2g. Set B(i)=i for 0≤i≤D and B(i)=2 for i>D. Including the two sentinels, the bounds and their reflections give

    ip+s+1−B(H−i)g  ≤  xᵢ  ≤  ip+B(i)g.

The right endpoint uses s+1≤2g. The first D disjoint blocks fit because N≥Dk.

Fix a pair of successive real holes and 2≤d≤D. Consider a window of d consecutive holes containing that pair, starting at xᵢ. Set u=i−1, v=H−i−d. The number of integers strictly between the two neighboring points xᵤ and x_{i+d} is at least

    (d+1)p+s−(B(u)+B(v))g.

One can choose the window with B(u)+B(v)≤D−d+4. If a sentinel is available, one contribution is zero and the other is two. Otherwise u runs over d−1 consecutive integers, and v decreases by the same amount. Their sum H−d−1 exceeds 2D because p≥2Dg, g≥2, and H=p+g−1. If some window has both indices greater than D, use it. Its sum of B-values is four. Otherwise the same side has index ≤D throughout. Indeed a switch between the two sides in one unit step would require u+v≤2D+1, whereas H−d−1>2D+1 follows from p≥4D and D≥3. Use the smallest near-side index, at most D−d+2. The other side contributes two.

For D≥4, p+s≥(D+4)g follows from p≥2Dg. When D=3, the integers in (p,p+g] are covered by multiples of 2 or 3. Hence p≡1 mod 6 and g=2 or 3. At g=2, p≥13 gives p+s≥15>14. At g=3, p≥19 gives p+s≥21. Thus in every case the chosen window has at least dk sites. The first dk of these sites contain a k-term progression in each residue modulo d. All d holes in the window must therefore have different residues modulo d. This excludes every d≤D dividing a gap between adjacent real holes. These gaps are odd, and they are at most p by the definition of D.

The total deficit in the t−1 real gaps is at most

    Σ[p−(x_{i+1}−xᵢ)] ≤ (t−1)p+2k−(N+1)=2g−1−s<p−1.

All the summands are nonnegative even integers. If two holes represented 1 and 2 modulo p, the intervening sum of deficits would be congruent to 1 or −1 modulo p. No even integer from 0 to p−2 has this property. Yet the two progressions of step p beginning at 1 and 2 require both residues. This contradiction proves the new lower bound.

## Sharpness of the lower onset

For N≤p(k−1), put t=⌊(N−2g)/p⌋. The usual formula Tₖ(N)=t for t≥D+1 cannot generally start at t=D. Suppose (D−2)g≥D and set N₀=Dp+2g. Choose m∈(p,k] with least prime divisor D. The D−1 holes k,k+m,…,k+(D−2)m lie inside [1,N₀]. The last hole is inside since its tail is at least p−(D−3)g>0. The tail is at most k−1 because

    N₀ ≤ 2k−1+(D−2)m.

Every admissible step d is at most D−1, as N₀≤D(k−1). Each is coprime to m. The residue argument from the construction therefore applies with spacing m. Conversely there are D−1 disjoint k-blocks since N₀−(D−1)k=p−(D−3)g>0. Consequently Tₖ(N₀)=D−1.

The only remaining parameter case is D=3 and g=2. Here k=p+2 is odd and divisible by 3. In fact Tₖ(N)=t already for t≥1 in the interval N≤p(k−1). For t=3, the smallest length is 3k−2. Two holes at that length must be (k−1,2k−1), (k,2k−1), or (k,2k). Every pair misses the progression 1,4,…,3k−2. For t=2, its initial length is 2k and two disjoint k-blocks force two holes. For t=1, all the lengths are between k and 2k−1, and the single hole k hits every progression. For the two smaller plateaus t=2,3, place holes at k,k+p,…,k+(t−1)p. The first and last margins are at most k−1 and all admissible steps are at most t and coprime to p.

## The prefix bound used above

Induct on H≥D+1 at N=Hp+2g, supposing that H−1 holes suffice. Include the same sentinels as before. The upper envelope xᵢ≤ip+B(i)g for i<H follows from the first D disjoint k-blocks and the induction hypothesis. They fit since Hp+2g−Dk≥p−(D−2)g. At i=H the sentinel is Hp+2g+1, so for the sentinel only use the looser bound Hp+Dg. Its reflection likewise suffices at i=0. For the outer neighbors needed in a window, an upper bound on the left neighbor and its reflected right neighbor only ever uses indices at most H−1, including index zero (where the upper envelope is exact).

For a fixed neighboring pair and d≤D, the window length lower bound now reads (d+1)p+(2−B(u)−B(v))g. If a sentinel can be used, one B-value is zero. Otherwise there are d−1 choices for u. If some choice has u>D or v>D, its B-sum is at most D+2. If both indices are at most D for every choice, their fixed sum is at most 2D−d+2, by adding the largest possible u and v and subtracting d−2. In every case d−2+B(u)+B(v)≤2D for some choice. The interval contains at least dk sites, and hence all adjacent real gaps are at most p. The largest permitted total length is 2k−1+(H−2)p=Hp+2g−1, one short of N. This proves the prefix bound for all H≥D+1 by induction.
