# Macroscopic graphs of near-minimal progression transversals

Let $p$ tend to infinity through primes, let $k=p+g$ for a fixed $g\ge0$, and assume $p$ is the largest prime at most $k$. Write $N=p(k-1)+s$, with $0\le s\le p$. Suppose $A\subset[0,N)\cap\mathbb Z$ hits all $k$-term progressions and $|A|=p+o(p)$. For $v=ki+a\in A$, $0\le a<k$, put one atom of mass $1/p$ at $(i/p,a/k)$ in $[0,1]\times\mathbb T$. Pass to any weak limit $\mu$. Its first marginal is ordinary Lebesgue measure $dx$. Indeed each full ordinary $k$-block requires one hit, there are $p+O(1)$ of these blocks, and at most $o(p)$ additional hits. We identify the two ends of the horizontal coordinate circle when using Fourier series. The horizontal marginal assigns the ends zero mass.

The following conclusions constrain every such weak limit.

* If the conditional measure at almost every horizontal position $x$ is a point mass at a measurable $f(x)$, then $f(x)=m x+c\pmod1$ almost everywhere for an integer $m\ge-g$. The same affine conclusion holds for a measurable atom of conditional mass strictly greater than $1/2$ almost everywhere. All points of its line carry a uniform component of the limiting measure.
* For every Lipschitz graph, all the mass it carries belongs to such uniform integer-slope line components. In particular a strictly convex differentiable graph with bounded derivative on a compact interval carries zero mass. The residual after removing all uniform atomic line components meets every Lipschitz graph in measure zero.
* A line of slope $m$ is excluded if $k+m$ has a fixed divisor $b\ge2$ along any subsequence giving this limit. At every fixed $g$ one can choose a sequence of primes along which the only allowed slope is the principal slope $-g$. These are limit statements for genuine interval transversals. They give no quantitative concentration in a single exact column when many nearby columns collapse onto the same line.

## Every moving window is nearly a complete residue system

Write $e(u)=\exp(2\pi i u)$ and denote the modulus in this proof by $d$. For every integer $d\ge1$ with $dk\le N$, each interval of length $dk$ contains a $k$-progression in each residue modulo $d$. Its occupancy in each residue is at least one. The complementary two intervals contain at least $\lfloor(N-dk)/k\rfloor-1\ge p-d-2$ disjoint ordinary $k$-blocks, so the window has at most $d+|A|-p+2=d+o(p)$ hits. Thus, uniformly over all windows and all integers $h$ not divisible by $d$, the absolute value of the sum of $e(hv/d)$ over the selected window sites is $o(p)$.

Disintegrate $\mu=dx\,\mu_x$ and put $F_j(x)=\int e(jy)d\mu_x(y)$ for $j\in\mathbb Z$. Fix $b\ge2$ and any integer $r$ with $k\equiv r\pmod b$ on a subsequence. Put $d=(k-r)/b$. Eventually $d>0$, $d/p\to1/b$ and $dk<N$. As $v=ki+a$ we have
$$
 e(hv/d)=e(hr i/d+h a/d)
       =e\big(hb(r i/p+a/k)\big)+o(1)
$$
uniformly at the available sites, for every fixed integer $h$. For any $0\le u<1-1/b$, take a window of length $dk$ starting at $k\lfloor pu\rfloor$. Its limiting horizontal support is $[u,u+1/b]$, whose endpoints have zero mass. The moving-window estimate gives, for every $h\ne0$,
$$
 \int_u^{u+1/b}e(hb r x)F_{hb}(x)\,dx=0. \tag{1}
$$
By continuity in $u$ this includes $u=1-1/b$. Absolute continuity of the moving integral gives equality of its integrands a.e. at $u$ and $u+1/b$. The exponential factors agree since $hr\in\mathbb Z$. Iteration gives
$$
 F_{hb}(x+1/b)=F_{hb}(x)\quad\text{a.e. on the circle}. \tag{2}
$$
This periodicity holds on the original limiting measure for every $b$: take a further subsequence with fixed residue of $k$ modulo $b$ when deriving it. In particular, at vertical frequency $j\ne0$ the only possible horizontal Fourier indices are multiples of $j$. For $|j|=1$ this imposes no restriction. Equivalently, the conditional laws of $by$ at $x$ and $x+1/b$ coincide for almost all $x$, by all their Fourier coefficients.

When $b=1$ and $r\ge g+1$, $d=k-r\le p-1$ also gives a valid window, now covering all but $O(1)$ rows. The same calculation at $u=0$ implies that $y+rx$ is Haar uniform on the circle under $\mu$. If $b\ge2$ divides $k-r$ along a subsequence, sum (1) over the $b$ consecutive windows to get Haar uniformity for $b(y+rx)$. This also applies for negative $r$. Therefore $\mu$ can put no mass on a line $y=mx+c$ with $m<-g$ or with a fixed $b\ge2$ dividing $k+m$ along a subsequence giving $\mu$.

## A measurable graph, including a majority atom

For a point mass or a majority atom, let $z(x)=e(f(x))$ denote its position. The majority location is measurable, for example by detecting which cells in successively finer dyadic partitions have mass above $1/2$ and taking their limit. The law of $by$ conditional on $x$ still has its unique majority at $b f(x)$. Equation (2) for all $h$ shows that $z(x+1/b)^b=z(x)^b$ almost everywhere. Put $s_b(x)=z(x+1/b)/z(x)$. Its values are $b$-th roots of unity. For coprime integers $b,d\ge2$, commutativity of the two translations gives
$$
 \frac{s_b(x+1/d)}{s_b(x)}
 =\frac{s_d(x+1/b)}{s_d(x)}=1,
$$
since the common value is both a $b$-th and a $d$-th root. All exceptional sets for these countably many translations can be removed simultaneously. Each $s_b$ is invariant under every $1/d$ with $(b,d)=1$. These generate a dense group of translations, so $s_b$ is constant a.e. by its Fourier series. Hence for every $b$ the Fourier frequencies of $z$ belong to one residue class modulo $b$. Two distinct integers cannot agree modulo every $b$, so there is just one frequency. As $|z|=1$, this gives $f(x)=mx+c$ a.e. The Haar exclusions above apply since this line has positive total mass.

At a fixed $g$, one can impose the simultaneous exclusions for all $m>-g$ on an infinite prime sequence. For every positive integer $a$ choose a different prime $q_a\nmid a$. For $j=1,2,\ldots$, the finitely many conditions $p_j\equiv-a\pmod{q_a}$ for $1\le a\le j$ specify a reduced residue by the Chinese remainder theorem. Dirichlet's theorem gives a growing prime with these congruences, chosen larger than all the primes involved and than $j$. Then $p_j$ is the last prime up to $p_j+g$ eventually, since the shifts $1,\ldots,g$ are all composite. Each fixed $k+m=p_j+(g+m)$ with $m>-g$ has its fixed divisor eventually. Only $m=-g$ can carry any line mass on this sequence. For a principal physical column $v\equiv c_0\pmod p$, the offset indeed satisfies $a\equiv c_0-gi\pmod p$, in accord with this slope.

## What any Lipschitz graph can carry

Let $\nu_m$ be the distribution of $y-mx$ under $\mu$ for the integer $m$. First, every singular part of this marginal lifts uniformly in $x$. To see this, for $h\ne0$ form the signed measure on $z=y-mx$ obtained by weighting $\mu$ with $e(hx)$. Its Fourier coefficient at $j\ne0$ is the integral of $e((h-jm)x)F_j(x)$, zero unless $j\mid h$ by (2). At $j=0$ it also vanishes because the horizontal marginal is uniform. It thus has a finite trigonometric-polynomial density. On any Lebesgue null set $E$ it is zero for each $h\ne0$, including after restriction to any Borel subset of $E$. It follows by Fourier uniqueness in $x$ that the restriction of $\mu$ to $y-mx\in E$ is exactly $dx\otimes (\nu_m|_E)$ in $(x,z)$ coordinates. In particular each atom of $\nu_m$ gives a uniform line component of the indicated mass. The singular lifts of distinct slopes are mutually singular, since on any one such component $y-m'x$ is Haar for $m'\ne m$.

For any Lipschitz real or locally lifted circle-valued $f$ and smooth nonnegative $w$ compactly supported in its horizontal chart, we have the exact identity
$$
 \int w(x)\mathbf 1_{y=f(x)}\,d\mu
   =\sum_{m\in\mathbb Z}\int w(x)\nu_m(\{f(x)-mx\})\,dx . \tag{3}
$$
Here and throughout the graph equality is taken modulo one. We detail the Fourier tail because arbitrary local graphs are allowed. Write $K_\delta(z)=(1-\|z\|/\delta)_+$ for $0<\delta<1/2$. Its Fourier coefficients are nonnegative, since it is the autocorrelation of an interval indicator divided by that interval's length. Their sum is $K_\delta(0)=1$ and the constant coefficient is $\delta$. Use this kernel in place of the indicator on the left. At frequency $j\ne0$ its contribution, before its coefficient, is $\int w(x)e(-j f(x))F_j(x)dx$. Put $B_j=w e(-j f)$. The allowed horizontal coefficients of $F_j$ at $jm$ are precisely $\int e(jz)d\nu_m(z)$ and have modulus at most one. Since $\|B_j'\|_2\le C(1+|j|)$, Parseval and Cauchy–Schwarz give uniformly in $j\ne0$,
$$
 \sum_{|m|>M}|\widehat B_j(-jm)|
 \le\left(\sum_{|m|>M}(2\pi jm)^{-2}\right)^{1/2}\|B_j'\|_2
 \ll_{w,f}M^{-1/2}.
$$
Consequently all the omitted slopes together contribute $O(M^{-1/2})$ to the smoothed integral, uniformly in $\delta$. For $|m|\le M$ the Fourier terms recombine into $\int w(x)K_\delta(mx+z-f(x))dx d\nu_m(z)$, up to the duplicated zero mode of total size $O(M\delta)$. Let $\delta\downarrow0$ at fixed $M$ by dominated convergence and then $M\to\infty$. Each term in the resulting sum is nonnegative, giving (3). A positive term requires an atom $c$ of $\nu_m$ and a positive-measure set on which $f(x)=mx+c$. If $f$ is strictly convex, every such exact real level set has at most two points, and reduction modulo one introduces at most countably many levels. This explains the claimed zero mass and the description of the residual.

In particular, for any fixed continuous Lipschitz graph $f$ that agrees on a null set with each integer-slope affine graph, any sequence of hitting sets as above has only $o(p)$ sites satisfying $\|a/k-f(i/p)\|\le\delta_p$ whenever $\delta_p\to0$. Otherwise take a convergent subsequence with a positive proportion in those bands and then intersect the nested closed bands of fixed positive widths around $f$, forcing positive mass on its graph. The conclusion holds also for $f_p$ converging uniformly to such an $f$. The restriction is automatic on intervals of strict convexity (allowing any fixed smooth real lift).
