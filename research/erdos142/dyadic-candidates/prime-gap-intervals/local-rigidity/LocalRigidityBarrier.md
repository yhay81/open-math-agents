# A logarithmic obstruction and a propagation test for singleton runs

Let an $n$-block be a consecutive interval of $n$ integers. In a *singleton run*, consecutive $n$-blocks each contain exactly one point of a set meeting every contained $n$-term arithmetic progression of positive difference. Write $L_m=\operatorname{lcm}(1,\ldots,m)$. There are nonaffine optimal hitting sets with a singleton run of length $(1-o(1))\log n$. Conversely, an affine subrun of length $t$ with $L_{t+1}\ge n$ forces the entire run to be affine. All logarithms are natural.

## Nonaffine optimal hitting sets

Take $M\ge3$ and $n>2M L_M$. Let $e$ be the largest integer at most $n$ congruent to one modulo $L_M$. Start with $x_0=n-1$ and take each of the $M-1$ gaps $x_{i+1}-x_i$ independently from $\{e,e-L_M\}$. Both gap sizes lie in $[1,n]$. Each offset $x_i-in$ starts at $n-1$ and drops by at most $2L_M-1$ per gap, so it remains in $[0,n)$. Each of the $M$ successive blocks therefore contains its indicated point.

Every positive difference of an $n$-term progression in $[0,Mn)$ satisfies $d\le M$, since $M<n$. For each $d\le M$, the selected points satisfy $x_i\equiv x_0+i\pmod d$. Fix one residue. Among the first $d$ blocks it has a hit, at a position below $dn$, and among the last $d$ blocks it has a hit at or above $(M-d)n$. Between two successive hits in that residue there are exactly $d$ chosen gaps, with total at most $dn$. In the residue's own coordinate, there are consequently at most $n-1$ unselected sites before the first hit, between successive hits, and after the last. This proves that every $n$-term progression is hit.

Every hitting set needs one point in each of the $M$ disjoint blocks. The construction thus produces $2^{M-1}$ distinct *optimal* hitting sets, including $2^{M-1}-2$ with nonconstant gaps. Since $\log L_M\sim M$ by the prime number theorem, any fixed $\varepsilon>0$ permits $M=\lfloor(1-\varepsilon)\log n\rfloor$ for all sufficiently large $n$, including prime $n$. For example, selecting the smaller gap only at the last step gives a nonaffine run containing $M-1$ consecutive affine sites. Placing all the exterior sites in the hitting set embeds these local examples as genuine singleton runs inside any longer interval tiled by the same blocks.

## Propagation of an affine subrun

Write $y_i$ for the increasing selected points of any singleton run. A gap between successive selected points is at most $n$, since a larger gap leaves $n$ consecutive sites unhit. In any $d$ consecutive blocks the $d$ points have different residues modulo $d$. Indeed, each residue supplies one disjoint $n$-term progression of step $d$ in the union of the blocks. These two observations are the local input used by [Korsky, Section 2](https://arxiv.org/html/2606.01780v2#S2).

Suppose $t\ge2$ successive sites form an affine subrun of positive step $e$, and there is one more neighbor on the right. Let $g$ be the gap to this neighbor. For $d\le t$ one obtains $\gcd(e,d)=1$ from $d$ successive affine sites. The same holds for $d=t+1$, because the $t$ currently affine sites have distinct residues inside the extended $(t+1)$-block window. A nonunit step modulo $t+1$ has order at most $(t+1)/2<t$. For each $2\le d\le t+1$, the last $d-1$ affine sites therefore leave exactly one residue unrepresented. The actual next point must take that residue, as must the affine prediction one step $e$ after the last site. Consequently

$$L_{t+1}\mid(g-e).$$

Both gaps lie in $[1,n]$. If $L_{t+1}\ge n$, they coincide. Repeating this argument, and applying the same proof after reflection to the left endpoint, extends the affine subrun through the entire singleton run. In particular, the longest affine stretch inside a genuinely nonaffine run has at most $(1+o(1))\log n$ sites. The examples above attain the leading constant one for this overlap bound.

The divisibility boundary itself is attained for every $M\ge3$ if the progression length may be chosen. Take $n=L_M+1$, start at $n-1$, choose all but one of the gaps equal to $n$ and the remaining gap equal to one. The offsets are $n-1$ up to the exceptional gap and zero afterwards. The residue and endpoint argument above applies. Taking the exceptional gap last gives $t=M-1$, with $|g-e|=L_{t+1}=n-1$.

The supplied Python program checks the small constructions against every actual progression and checks the propagation congruence on exhaustively generated short singleton runs. This concerns a local step in the varying-length square-scale argument. It gives no unconditional $O(\log n)$ upper bound on the total length of a nonaffine run.
