# Saving below twice the progression length in a dyadic square

Put F(N,k)=N−rₖ(N), the minimum number of points meeting every k-term progression of positive difference in [0,N−1]. A prime near a growing progression length gives the following explicit construction for composite square roots, including k=2ᵃ. For example,

$$r_{2^{64}}(2^{128}) \ge 2^{128}-2^{65}+337{,}863{,}195.$$

Here the subscript is k=2⁶⁴. For comparison, the existing general prime-modulus bound due to Truss is F(k²,k)≤p+⌈(k−1)²/p⌉ for the largest prime p≤k. Korsky's 2026 theorem saves order √(p/log p) below 2p when the progression length itself is prime. We adapt his row-and-column alteration by reserving safe positions for the extra step sizes and repairing vertical columns. The proof works for any nearby prime with the stated parameters. The table gives lower bounds for the true extremal number, with the progression length growing. [Korsky, v2, introduction and section 4](https://arxiv.org/html/2606.01780v2) · [Earlier dyadic strip with exact values](DyadicHoles.md)

## Finite rectangular form

Let p≤k be prime, N≥hp, D=⌊(N−1)/(k−1)⌋<2p, and
    G=max(0,D−p), rows=⌈N/p⌉, R=max(0,rows−k).
Choose integers h≥2, B≥1 such that h<p, R≤h−1 and h(h+1)(G+B)<p. Then
    F(N,k) ≤ rows + p − h + G + B R + ⌊p h² / 2ᴮ⌋.

Write integers as zp+r with 0≤r<p. Put H=hB and J=hG. Select all multiples of p from hp onwards. Select the whole row h−1 except for the H consecutive columns J+1 through J+H. Independently in each exceptional column select a uniform row from 0 through h−1. These three groups use at most rows+p−h points. Add the G sites immediately before row h−1, which prevents a step of size at most p+G from jumping past that row unseen. All sites mentioned lie in the interval under the hypotheses.

For step p, each column has at most rows entries. Every k consecutive entries of a column, when such a window exists, include every row between R and k−1 that belongs to the column. The row h−1 already covers the ordinary columns. If an exceptional column chose a row less than R, insert its site at row h−1. The expected additional cost is H R/h=B R.

Now consider an unhit progression with d≠p. Its first p terms run through all columns since 1≤d<2p. The progression thus meets column zero, necessarily at a point zp with z<h. If it crosses hp let x be its last term below hp. The G guard sites require x=(h−1)p+r in the final row. Its unselected column must satisfy J<r≤J+H. Also zp<x and x−zp=ℓd with ℓ≥1.

* If d<p, put u=p−d. Crossing gives u≤r. As (h+1)(J+H)<p we have (h+1)(p−u)>hp, hence ℓ≤h. The multiple-of-p condition now says r+ℓu≡0 mod p, although 0<r+ℓu≤(h+1)(J+H)<p.
* If d>p then ℓ<h since ℓd<hp. Thus 0<ℓ(d−p)≤hG=J<p. Modulo p this equals r, contradicting r>J.

Every remaining unhit progression is therefore contained in the first hp sites, and its step is at most h (use k≥p and h<p). There are at most p h² possible progressions in this strip. For a fixed one the first p terms meet every exceptional column once, so the probability that all H sampled rows miss it is (1−1/h)ᴴ<2⁻ᴮ. The latter inequality follows by expanding (1+1/(h−1))ʰ>2. Insert one site from each remaining missed progression. Linearity of expectation bounds the sum of both kinds of repairs. The final number of points is integral, giving the displayed floor.

## Dyadic squares

For N=k², k=p+g, the parameters are G=g+1 and R=g+⌈g²/p⌉. In particular, if g=O(log k), choosing B of order log k and h a small fixed multiple of √(k/log k) saves Ω(√(k/log k)) below 2k. More generally the same construction saves Ω(√(k/(g+log k))) whenever g log k=o(√(k/(g+log k))). These are implications from the actual prime gap. The calculation below certifies individual exponents without any conjecture on primes near powers of two.

The final column is the guaranteed saving S in $F(2^{2a},2^a)\le 2^{a+1}-S$, equivalently $r_{2^a}(2^{2a})\ge 2^{2a}-2^{a+1}+S$.

| a | g=2ᵃ−p | B | h | S |
|---:|---:|---:|---:|---:|
| 24 | 3 | 39 | 624 | 452 |
| 31 | 1 | 50 | 6,425 | 6,244 |
| 32 | 5 | 51 | 8,679 | 8,223 |
| 48 | 59 | 76 | 1,438,633 | 1,426,302 |
| 61 | 1 | 95 | 154,180,340 | 152,796,460 |
| 64 | 59 | 100 | 339,546,977 | 337,863,195 |
| 127 | 1 | 195 | 929,333,540,634,671,583 | 926,407,343,922,471,071 |

The standard-library Python verifier checks the integer hypotheses and coefficients, including the unreduced horizontal repair floor. It certifies every selected p via full factorizations of p−1 or the Lucas–Lehmer test. It also checks the crossing exclusions against all possible progressions for 41,160 finite parameter-and-step cases and includes the Mersenne example a=521. [Verifier and certificates](check_near_prime_square.py)
