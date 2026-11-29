# An exact formula for ordinary intervals near the square-root scale

Let $k$ be composite, let $p$ be the largest prime at most $k$, and put $g=k-p$. Take an integer $G\ge3$ such that each integer $z$ with $p<z\le k$ has a divisor in $[2,G]$. One may take the maximum of three and the least prime factors of those integers, or simply $\lfloor\sqrt{k}\rfloor$ when it is at least three. Suppose
\[
 g\ge2,\qquad G\ge3,\qquad p\ge2Gg .
\]
For every integer $N\le p(k-1)$ with $t=\lfloor(N-2g)/p\rfloor\ge G+1$, the ordinary interval extremal number satisfies
\[
                 \boxed{\quad r_k(N)=N-\left\lfloor\frac{N-2g}{p}\right\rfloor.\quad}
\]
For example $r_{76}(2048)=2021$, $r_{185}(32768)=32588$, and $r_{1029}(1048576)=1047550$. The floor shift matters: in each of those examples one fewer hole is needed than deleting a whole residue class modulo $p$. This is an exact result with growing progression length.

## The threshold for a given number of holes

A hole set hits every ordinary $k$-term progression of positive difference. We prove by strong induction that, for every $H\ge G+1$, an interval of length $Hp+2g$ needs at least $H$ holes. Translate the interval to $[1,L]$ with $L=Hp+2g$. If there were fewer than $H$ holes, add holes up to exactly $H-1$. Write them as $x_1<\dots<x_{H-1}$, with sentinels $x_0=0$ and $x_H=L+1$.

For $1\le i\le G$, each of the first $i$ consecutive blocks of length $k$ needs a hole, so $x_i\le ik$. These blocks fit because $L-Gk\ge p-(G-2)g\ge0$. For $G<i<H$, the induction hypothesis gives $x_i\le ip+2g$. Set $B(0)=0$, $B(i)=i$ for $1\le i\le G$, and $B(i)=2$ for $i>G$. For $0\le i<H$ the preceding estimates give $x_i\le ip+B(i)g$, also for the reflected hitting set.

Fix neighboring holes $x_j,x_{j+1}$ and a difference $2\le d\le G$. Choose a window of $d$ consecutive holes starting at $x_i$ and containing this pair. Set $u=i-1$ and $v=H-i-d$, the numbers of holes strictly to the left and right of the window. The open interval between the neighboring holes or sentinels contains at least
\[
 (d+1)p+(2-B(u)-B(v))g
\]
sites. We claim a window can be chosen so that $d-2+B(u)+B(v)\le2G$. If a permissible window reaches an endpoint then $u=0$ or $v=0$ and the other penalty is at most $G$. Otherwise all $d-1$ window positions containing the pair are permissible. If any position has $u>G$ or $v>G$, its penalty sum is at most $G+2$. In the remaining case $u,v\le G$ throughout and $u+v$ is constant. The range of $u$ has width $d-2$, so its minimum is at most $G-(d-2)$ while the corresponding $v$ is at most $G$. This proves the claim in every case.

The selected interval has at least $dk$ sites since $p\ge2Gg$. Any $dk$ consecutive integers there contain $d$ disjoint $k$-term progressions of step $d$, one per residue class. The $d$ holes in the window must therefore have distinct residues modulo $d$. In particular the chosen adjacent pair's gap is not divisible by $d$.

Every interior gap is at most $k$ since it cannot leave $k$ consecutive uncovered sites. Every potential gap in $(p,k]$ has one of the excluded divisors, so every gap is at most $p$. The first hole is at most $k$ and the last is at least $L-k+1$. These bounds and the $H-2$ interior gaps imply
\[
 L\le 2k-1+(H-2)p=Hp+2g-1,
\]
a contradiction. This completes the induction, including its initial value.

## A matching set of holes

The preceding threshold applied at $H=t$ shows that $[1,N]$ needs at least $t$ holes. Use exactly the $t$ sites $k,k+p,\ldots,k+(t-1)p$. The final hole is $tp+g\le N$ and is strictly above $N-k$. For an admissible difference $d$, the upper bound on $N$ gives $d<p$. Also $N\le(t+1)p+2g-1$ and $(t+1)(g-1)>2g-2$, so $d\le t$. The first $d$ holes meet every residue modulo $d$ within the first $dk$ sites. The last $d$ meet every residue within the last $dk$ sites. Consecutive holes in any one residue differ by exactly $dp\le dk$. Each run of $k$ consecutive sites of that residue therefore contains a hole.

## Relation to mixed van der Waerden numbers

Let $w_2(k;H)$ be the smallest length such that $H-1$ singleton colors and one remaining color cannot avoid their respective two-term and $k$-term progressions. This is exactly the first length requiring at least $H$ holes. The proof gives $w_2(k;H)=Hp+2g$ for $G+1\le H\le k-2$ under the displayed hypotheses. For the lower side at $Hp+2g-1$, the $H-1$ holes with spacing $p$ work by the same endpoint argument as above, also at $H=G+1$.

Landman, Robertson and Culver's Section 3 theorem gives exact mixed values with conditions involving $H$, the number of primes through $H$, and the nearest admissible gap. For their composite-$H$ case with $j\ge3$, their sufficient condition is $k\ge\pi(H)^3(H-2)$. When $H\ge G+1$ and $H<p$, the last $H$-rough number through $k$ is $p$, so their candidate $Hk-g(H-2)$ agrees with $Hp+2g$. Here the sufficient gap condition depends on $k$ and $g$ and works throughout the interval range stated above. For example $k=185$, $H=181$ is also covered by our threshold even though $p=H$; the direct proof requires no roughness of $p$ at modulus $H$. Korsky proves the leading-order above-square-root result. Version 2 proves a near-linear excess in the hitting number at the square transition via singleton runs. The proof above uses strong induction and sliding residue windows with a choice of residue window for each pair of neighboring holes. [Landman, Robertson and Culver, Section 3](https://arxiv.org/pdf/math/0507019) · [Korsky, Hitting Arithmetic Progressions at the Square-Root Scale](https://arxiv.org/html/2606.01780v2#S1)

The [arithmetic verifier](verify.py) evaluates the theorem for every eligible $k$ between $\lfloor\sqrt N\rfloor+1$ and $2\lfloor\sqrt N\rfloor$ for $N=2^j$, $7\le j\le32$, and checks the bounds used in the proof. It also checks both sides of three small threshold examples by a separate exhaustive search. The larger counts are applications of the proof. [Verification output](verification.txt)

At the first length above the stated upper range, $N=p(k-1)+1$, exactly $k-2$ holes suffice. At the next length, $N=p(k-1)+2$, exactly $k-1$ are needed. The second length introduces two distinct residue classes that must both be hit by progressions of difference $p$. The threshold $t\ge G+1$ is also sharp with a small family of exceptions. [Boundary proof and tests](boundary/README.md)

For every sufficiently large dyadic interval (and every other sufficiently large interval), the increase of the extremal number when the progression length grows by one has size $N^{1/2+o(1)}$ at an explicitly located index near $\sqrt N$. This follows from a rectangular adaptation of Korsky's argument. It gives an asymptotic for the logarithm of an adjacent difference. [Dyadic jump and two-sided estimates](rectangle/dyadic-jump.md) · [Rectangular proof](rectangle/README.md)

The full equality for $N\le p(k-1)$ is now proved for the event's exact ordinary extremal number in Lean 4.33.1. The induction works on an increasing sequence meeting every progression. Extending a finite complement by every site beyond the interval lets the theorem apply to an actual extremizing set. The four files were compiled with warnings treated as errors. The final declaration reports propext, Classical.choice and Quot.sound. [Window lemma](PrimeGapWindow.lean) · [Strong induction](PrimeGapInduction.lean) · [Grid construction](PrimeGapGrid.lean) · [Final exact equality](PrimeGapInterval.lean)

At the start of the square-root transition there are exact plateaus. For sufficiently large primes $p$ and $1\le s\le c\sqrt p/\log p$, one has **$r_p(p(p-1)+s)=(p-1)^2$**. If $k=p+g$ is composite and $g(g+s)\le c\sqrt k/\log k$, then **$r_k(p(k-1)+s)=p(k-1)-k+3$**. Both results come with classifications of the optimal points removed. These are paper proofs using Korsky’s local affine-rigidity lemma. [Prime case and exact counting](initial-strip/README.md) · [Composite case](initial-strip/CompositePlateau.md)

The exact prime plateau persists up to an offset of p exp(−6√log p). In particular every fixed power p^(1−ε) fits for sufficiently large p. In the composite case the corresponding condition is g²(g+s+2)≤p exp(−6√log p). A final choice of modulus brings the long pieces onto a single residue column and forces its internal sites. [Proof, ranges and equality cases](initial-strip/LongPlateau.md)

For prime progression length the first offset s₀ at which the exact plateau ends satisfies c p/(log p)^14 ≤ s₀ ≤ C p/log p. The lower side compares local progressions across dyadic moduli. The upper side groups differences by their two smallest remaining prime factors, assigns distinct residue pairs using multiplicative characters, and removes a site of the principal column. The order of log(p/s₀) is therefore log log p. [Persistence proof](initial-strip/DyadicColumn.md) · [Exit construction and finite witnesses](initial-strip/PlateauExit.md)
