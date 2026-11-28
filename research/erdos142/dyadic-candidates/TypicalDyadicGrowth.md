# Matching local growth for the actual extremal function on most dyadic scales

Fix $k\ge3$ and put $r(N)=r_k(N)$. For most dyadic exponents $j$ we can match the growth of the **actual** extremal function on a whole interval around $2^j$:
$$\frac{r(2^{j+h})}{r(2^j)}=(1+o(1))2^h.$$
The error is uniform in the specified shifts $h$. This is a relative growth law. The anchor $r(2^j)$ itself is the unknown extremal number. The results below quantify “most” uniformly over intervals of exponents, even ones very far from zero.

Let $D(j)=\log(2^j/r(2^j))$ (natural logarithm), $u=\lceil\log_2 k\rceil$, and $\gamma=1/u$. Interval splitting gives monotonicity of $D$, while the no-carry product gives $D(j+T)-D(j)\le D(T)+\log 2$. Rankin's construction in the quantitative form of O'Bryant gives $D(T)=O_k(T^\gamma)$; for all $k\ge3$ a uniform $O(\sqrt T)$ bound follows from the three-term construction. [Dyadic partition and product](Density.md) · [O'Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/abs/0811.3057)

## Exact exceptional-set bound

For any $b,T,w\ge0$ and $\eta>0$, in the $T$ starting positions $b\le j<b+T$ the number with $D(j+w)-D(j)\ge\eta$ is at most
$$\frac{w}{\eta}\big(D(T)+\log 2\big).$$
Indeed summing the nonnegative increments across their $w$ steps in the other order yields the identity
$$\sum_{j=b}^{b+T-1}(D(j+w)-D(j))=\sum_{i=0}^{w-1}(D(b+i+T)-D(b+i)).$$
The right-hand side has the stated bound before division by $\eta$. At every remaining position,
$$e^{-\eta}2^h r(2^j)\le r(2^{j+h})\le 2^h r(2^j)\qquad(0\le h\le w).$$
For centered windows apply the same argument with width $2w$ and with the search starting at $j-w$. The same factor $e^{\pm\eta}$ controls all ratios of densities between any two sites of a good window.

In particular, whenever $w(T)=o(T^{1-\gamma})$, choose $\eta(T)\to0$ with $w(T)T^{\gamma-1}/\eta(T)\to0$. In **every** interval of $T$ exponents, independently of its starting point, the proportion of bad window starts tends to zero. For fixed window width and any fixed positive tolerance the exceptional exponents have zero upper Banach density. On blocks $[2^s,2^{s+1})$ of exponents the estimates give one set of natural density one on which the relative error tends to zero at widths such as $j^{1-\gamma}/\log(2+j)$. Taking $\eta=1/\sqrt{\log T}$ is enough in this example.

For $k=3,4$ this permits widths $o(\sqrt T)$, and for $5\le k\le8$ it permits widths $o(T^{2/3})$. A deficit profile $D(j)=j^\gamma$ obeys monotonicity and subadditivity but has a nonvanishing change over widths proportional to $j^{1-\gamma}$. Thus the scale achieved by this argument reflects the size of its input envelope.

## Intermediate integer lengths and sparse upper and lower candidates

Partitioning an interval into pieces of length at most $m$ gives $r(n)/n\le(1+m/n)r(m)/m$ for $n\ge m$. The reverse comparison with a longer endpoint $M\ge n$ is $r(n)/n\ge (r(M)/M)/(1+n/M)$. In a good window, choose dyadic endpoints at least $H$ exponents below and above the entire range of integers being compared. The resulting extra ratio factors are at most $1+2^{-H}$. Taking $H\to\infty$ slowly within the window budget proves the same leading-constant-one statement simultaneously for every integer length in the inner range, normalized by its length. In terms of ordinary lengths the conclusion holds outside a set of logarithmic density zero for each fixed dilation, since each dyadic shell has the same logarithmic weight.

A predetermined sparse table also gives matching upper and lower interpolation at most exponents. For example, take integer anchors $j_i=\lfloor i^a\rfloor$ with $1<a<u$. For $j_i\le j\le j_{i+1}$ the two bounds are $2^{j-j_{i+1}}r(2^{j_{i+1}})$ and $2^{j-j_i}r(2^{j_i})$. Their ratio tends to one on a set of exponents of density one: the gap between anchors is $O(j^{1-1/a})=o(j^{1-1/u})$, so at most a zero proportion of exponents in each dyadic block are covered by gaps with appreciable deficit change, by the centered window bound. In particular for $k=3$ one can use the same fixed table $j_i=\lfloor i^{3/2}\rfloor$ at every stage. No values between successive anchors enter these candidate bounds.

## What a near-equality says about every extremizer

Suppose $N=2^j$, $m=2^{j-h}$ and $D(j)-D(j-h)\le\eta$. For **any** partition of $[1,N]$ into $q=N/m$ arithmetic progressions of length $m$, restrict any maximizing $k$-free set $A$ to the parts. Each restriction has at most $r(m)$ sites. The sum of the $q$ deficits from $r(m)$ is $q r(m)-r(N)\le(1-e^{-\eta})q r(m)$. Thus for any $\tau>0$, at most $(1-e^{-\eta})q/\tau$ parts have fewer than $(1-\tau)r(m)$ sites. This holds for all partitions at once, including the partitions into ordinary blocks, the residue classes modulo $q$, and partitions obtained by cutting into blocks first and then splitting the blocks into residue classes.

Equivalently, for a uniformly chosen point of $A$ the distribution on the $q$ parts is within $1-e^{-\eta}$ in total variation of uniform. Its pointwise probability is at most $e^\eta/q$, which implies $\min(P_i,1/q)\ge e^{-\eta}P_i$ for every part. These conclusions apply directly to the extremizers, without any averaging over possible extremizers. They describe typical dyadic windows and do not imply a pointwise asymptotic formula at all lengths.

## Every long progression, including unaligned ones

There is a stronger consequence for the true maximizing sets. Fix $0<c<1-1/u$. On a set of dyadic exponents $j$ of density one, with $N=2^j$, **every** maximizing set $A$ and **every** ordinary progression $P\subset[1,N]$ of length $L\ge N/j^c$ satisfy, uniformly,
$$|A\cap P|=(1+o(1))r_k(L)=(1+o(1))\frac{L}{N}r_k(N).$$
Thus in this range no interval, residue class, or progression of arbitrary starting point and step can be substantially underfilled or overfilled. This concerns any exact extremizer at a good scale. One may also take sets of size $(1-o(j^{-c}))r_k(N)$.

Here is a finite estimate giving the extra uniformity. If $m\mid N$, $r(N)/N\ge e^{-\eta}\sigma$ where $\sigma=r(m)/m$, and $P$ has positive step $d$, then
$$
\sigma[L-(1-e^{-\eta})N-(d+1)m]\ \le\ |A\cap P|\ \le\ r_k(L)\ \le\sigma(L+m).
$$
Partition the complement of $P$ along the residue classes modulo $d$. It consists of at most $d+1$ consecutive runs in these classes since only one class was cut. Split each such run into progressions of length at most $m$. There are at most $(N-L)/m+d+1$ pieces; they each contain at most $r(m)$ sites of $A$. Subtract their combined upper bound from $r(N)$ to obtain the lower estimate. The same upper estimate on the target progression follows by splitting it into pieces of length $m$.

On any block of $T$ consecutive exponents take $w=\lceil 3\log_2(2T)\rceil$, $m=N/2^w$, discarding at most $w$ initial exponents if $j<w$. The backward-window estimate gives $D(j)-D(j-w)\le\eta$ except for $O_k(wT^{1/u}/\eta)$ indices. For $L\ge N/q$, $q=T^c$, we have $d\le 2q$ for $L\ge2$. The relative errors in the finite estimate are $O(q\eta+q^2/2^w)$. Choose $\eta$ between $wT^{1/u-1}$ and $1/q$ so that both ratios to their respective endpoints tend in the required direction. For example take their geometric mean. This proves the uniform assertion on every long block, with $T^c$ in place of $j^c$. Applying it to $T\le j<2T$ yields the density-one version (a constant factor in $q$ does not change the proof). More generally $q$ can grow provided $q\log T=o(T^{1-1/u})$.

For exact rational Fourier frequencies this implies
$$
\max_{2\le d\le j^c,\ d\nmid a} \frac{1}{|A|}\left|\sum_{x\in A}e^{2\pi i ax/d}\right|=o(1).
$$
Apply the count to each residue class of $[1,N]$; a fixed-factor enlargement of the range covers the integer rounding in its length. The relative errors sum to $o(|A|)$, and the unrestricted interval contributes at most $O(d)$ to its exponential sum. For $1\le |b|=o(j^c)$ the same normalized conclusion holds at $b/N$ by splitting into intervals of length about $N/j^c$ and approximating the character by a constant on each interval.

## Relative exponents can be examined on these uniformly distributed extremizers

Write $D_3,D_4$ for the two deficits and $R(j)=D_4(j)/D_3(j)$ at sufficiently large $j$. Every accumulation value of $R$ is still attained on a sequence with the progression uniformity above for **both** kinds of extremizer. In particular no candidate value of the unresolved first-crossing exponent can be eliminated solely by the existence of these uniformity properties.

Indeed let $s=D_3(j)\to\infty$. Take a block of $T=\lfloor s^{2-\delta}\rfloor$ exponents starting at $j$, with a fixed small $\delta>0$. By the no-carry bound, $D_i$ changes by only $O(\sqrt{T})=o(s)$ throughout this block for $i=3,4$. Since $0\le D_4(j)\le D_3(j)$, $R$ changes by $o(1)$. The bad proportions for $k=3,4$ together still tend to zero. Choosing $c<1/2$ sufficiently close to $1/2$ shows that for **any** fixed $\xi>0$ one can demand uniformity for all progression lengths $L\ge N/s^{1-\xi}$ along a sequence attaining the selected accumulation value (the meaningful claim is $0<\xi<1$). Raghavan's three-term upper bound gives $s\gg j^{1/6}/\log j$, so every fixed range $L\ge N/(\log N)^{1/6-\xi}$, $0<\xi<1/6$, follows as a consequence. [Precise first-crossing index](H2CriticalExponent.md) · [Raghavan, v3](https://arxiv.org/abs/2603.27045v3)

The finite double-sum identity, exceptional-count inequality, and abstract near-equality partition estimate compile in Lean with warnings treated as errors; their axiom reports contain only propext, Classical.choice and Quot.sound. The applications to $r_k$, the unaligned-progression estimate and the asymptotic conclusions above are paper arguments. [Lean finite estimates](DyadicPlateaux.lean)
