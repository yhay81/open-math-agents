# All conditional atoms of a divisible Fourier spectrum

Let $\mu=dx\,\mu_x$ be a probability measure on $\mathbb T^2$ with Haar horizontal marginal. Assume that for every $n\ge2$ the law of $ny$ under $\mu_{x+1/n}$ is the same as under $\mu_x$, for almost every $x$. This is equation (2) of [LimitGraphs.md](LimitGraphs.md) in measure form, and is satisfied by the macroscopic limits of the true interval problem described there. Write $\pi_n(y)=ny$ on the circle. We use multiplicative notation $z=e^{2\pi i y}$ when multiplying locations by phases.

**Theorem.** There are at most countably many distinct integer-slope lines $y=mx+c$ with positive weights $a_{m,c}$. Almost everywhere, all the atoms of $\mu_x$, with their full weights, are exactly the points $mx+c$ of these lines, with weights $a_{m,c}$. The residual conditional law is atomless almost everywhere. In particular the residual gives zero mass to every measurable graph. This classifies arbitrary ties among the atomic weights and allows simultaneous diffuse mass. The restrictions on admissible integers $m$ from the moving windows in [LimitGraphs.md](LimitGraphs.md) apply to every line. Diffuse kernel measures are possible under the stated Fourier assumption, for example product Haar measure.

## Constancy of the atomic weights

For a probability $\nu$ on the circle let $P_h(\nu)=\sum_y\nu(\{y\})^h$ for integers $h\ge2$. This is the probability that $h$ independent samples coincide. Under $\pi_q$ it can only increase. For a prime $q$, let $C_q(\nu)=P_2((\pi_q)_*\nu)-P_2(\nu)$. This counts the probability of a pair of distinct sites that become equal modulo the $q$-folding. These pair events are disjoint for distinct primes, so $\sum_{q\ {\rm prime}}C_q(\nu)\le1$. By taking a union over pairs among $h$ samples,
$$
 0\le P_h((\pi_q)_*\nu)-P_h(\nu)\le {h\choose2} C_q(\nu).
$$
All observations are measurable in $x$, for instance by writing them as integrals of diagonal indicators against finite powers of the kernel.

The folded laws at $x$ and $x+j/q$ are equal for each integer $j$. Therefore the $L^1(dx)$ distance between $P_h(\mu_x)$ and its translate by $j/q$ is bounded by $2{h\choose2}\int C_q(\mu_x)dx$, uniformly in $j$. The bound tends to zero along primes $q\to\infty$. Approximate an arbitrary circle translation by $j/q$ and use continuity of translation in $L^1$. This proves $P_h(\mu_x)$ is constant a.e. The kernel $(\pi_n)_*\mu_x$ satisfies the same original folding hypothesis, since the maps commute, so $P_h((\pi_n)_*\mu_x)$ is also constant a.e. for every $h,n$. We take a common full-measure set for all these assertions and their countably many rational translates.

The finite measure $\sum_y \mu_x(\{y\})^2\delta_{\mu_x(\{y\})}$, summing just over atoms, has all of its moments fixed by the numbers $P_h$, $h\ge2$. Polynomials determine finite measures on $[0,1]$, so the whole multiset of positive atom weights is independent of $x$ almost everywhere. If there are atoms, let $a>0$ be the largest weight, $K$ its finite multiplicity, and $b<a$ the largest strictly smaller weight, using zero if there is none. Let $V(x)$ be the set of the $K$ largest-atom locations. These finite point sets and their power sums are measurable. For example the function $(x,z)\mapsto\mu_x(\{z\})$ is measurable as the decreasing limit of kernel masses of shrinking closed balls. The sum of any bounded measurable function over the top atoms is $a^{-1}$ times its integral against $\mu_x$ restricted to this measurable locus.

For all sufficiently large primes $q$, $C_q(\mu_x)$ is a constant smaller than both $2a^2$ and $a(a-b)$. Thus no two top atoms merge under $\pi_q$. A folded atom of total mass $u\ge a$ with no top atom would contribute at least $u(u-b)\ge a(a-b)$ to the increase of $P_2$, because each of its constituents is at most $b$ and non-atomic mass stays non-atomic under a finite-to-one map. Hence the images of $V(x)$ are exactly the distinct folded atoms of mass at least $a$. It follows that
$$
 \pi_q V(x+1/q)=\pi_q V(x),
 \qquad \pi_q\text{ is injective on } V(x)
 \tag{1}
$$
for all sufficiently large primes, almost everywhere. For a fixed such $q$ and distinct varying primes $r$, the pair events that a difference dies under $qr$ but survives under $q$ are mutually disjoint. Their probabilities $P_2((\pi_{qr})_*\mu_x)-P_2((\pi_q)_*\mu_x)$ are constants summing to at most one. For all sufficiently large primes $r$ this probability is below $2a^2$. By the injectivity in (1), we conclude that
$$
 \pi_{qr}\text{ is injective on }V(x)\quad\text{a.e.}
 \tag{2}
$$
for every fixed good $q$ and all sufficiently large primes $r$ (the cutoff may depend on $q$).

## A finite collection of measurably moving points

We show that any nonempty finite measurable field $V$ of constant cardinality $K$ with (1) and (2) is a finite union of rational-slope graphs on $0\le x<1$. Only sufficiently large prime foldings are required in this step.

For each sufficiently large prime $q$, the point $z\in V(x)$ has a unique match $T_q(x,z)=(x+1/q,z_q)$ in $V(x+1/q)$ with $z_q^q=z^q$, using multiplicative notation. These maps are fibrewise bijections. Their increments $s_q(x,z)=z_q/z$ are $q$-th roots of unity. They are measurable, as the matching is unique among the finitely many candidates $z\zeta$ for $\zeta^q=1$. For a fixed such $q$ and all sufficiently large primes $r$, the two paths $T_q T_r$ and $T_r T_q$ have the same terminal point. Indeed both have the same horizontal coordinate and the same $qr$-th power there, where (2) ensures uniqueness. The quotient of their $q$-increments, which is also the quotient of their $r$-increments in the opposite order, is in both root groups, hence equals one. In particular
$$
 s_q(T_r(x,z))=s_q(x,z).
$$

For a fixed $q$, partition $V$ into the level sets of $s_q$. Each level set is preserved by $T_r$ for all sufficiently large primes $r$ (depending on $q$). Its horizontal fibre cardinality is consequently invariant under each $1/r$ and is constant almost everywhere, by Fourier uniqueness or density of these rotations. Every nonempty level set again satisfies (1) for all its sufficiently large primes, by restriction of the fibre bijections. It inherits (2) as an injectivity property from $V$.

Proceed by induction on $K$. If some sufficiently large $q$ splits the field into two or more positive-cardinality level sets, apply the induction hypothesis to each smaller field. Otherwise, for every sufficiently large prime $q$ there is a constant $q$-th root $\lambda_q$ with $V(x+1/q)=\lambda_q V(x)$ almost everywhere. This includes the case $K=1$. The power sums $S_j(x)=\sum_{z\in V(x)}z^j$ obey $S_j(x+1/q)=\lambda_q^j S_j(x)$. Thus each $S_j$ is either zero a.e. or a single Fourier mode $c_j e^{2\pi i n_j x}$. In fact its nonzero Fourier indices must coincide modulo every sufficiently large prime, so at most one integer is possible. At least one $S_j$, $1\le j\le K$, is nonzero: otherwise Newton's identities would make the product of the $K$ unit locations zero. For any two nonzero power sums the eigenvalues satisfy $e^{2\pi i(l n_j-j n_l)/q}=1$ for all sufficiently large primes. Hence $n_j/j=n_l/l=\gamma$ for one rational $\gamma$. For almost every $x$ the first $K$ power sums of the $K$ points $e^{-2\pi i\gamma x}V(x)$ are now constant, taking $x\in[0,1)$. They determine the monic degree-$K$ polynomial with those roots by Newton's identities. Thus the multiset of points is constant after this rotation, proving that $V$ is a finite union of rational-slope graphs. This argument allows a nonintegral common slope when only sufficiently large primes are tested.

## Returning to all foldings

Each obtained graph is Lipschitz on compact subintervals of $0<x<1$ and has positive mass under the original $\mu$ there. The exact Lipschitz graph formula (3) in [LimitGraphs.md](LimitGraphs.md), which uses all foldings, excludes every noninteger rational slope, since such a line meets any integer-slope line in at most countably many sites. Thus each graph of the top-atom field has integer slope. Distinct affine lines agree on a null set of horizontal positions, unless they coincide everywhere. As the atoms at each of these positions already have full weight $a$, the top field gives exactly the corresponding uniform line components.

Subtract these positive uniform components from $\mu$. Each integer-slope line independently satisfies every folding identity. If there is positive mass left, its horizontal marginal is a constant times Haar and the normalized residual satisfies the same hypotheses. Repeat the construction for the next atom weight. There are only countably many positive weights, and only finitely many above each positive threshold. This process exhausts all conditional atoms on a common full-measure set. Integrating a graph indicator against the remaining conditional measures proves the final assertion.
