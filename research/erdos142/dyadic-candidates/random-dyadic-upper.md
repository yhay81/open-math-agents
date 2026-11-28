# Sparse random upper certificates for the five-term extremal number

Let $r(X)$ be the maximum size of a subset of $X\subseteq[N]$ avoiding nonconstant five-term arithmetic progressions, $r(N)=r([N])$, and $\rho_j=2^{-j}r(2^j)$. All logarithms are natural. For $N=2^j$ and all large $j$, put
$$h=h_j=\left\lfloor j^{2/3}/(\log j)^3\right\rfloor,\quad \ell=2^{j-h},\quad b=b_j=\left\lfloor 2^{h/4-2\sqrt j}\right\rfloor.$$
Assign the $N$ integers independently and uniformly to $b$ colours, obtaining $X_1,\ldots,X_b$. Define
$$U_j=\sum_{c=1}^b r(X_c),\qquad u_j=N^{-1}\mathbb E U_j.$$

**All-scale inequalities.** Every partition, including every atypical one, certifies $r(N)\le U_j$. For every sufficiently large dyadic exponent $j$,
$$\boxed{\quad \rho_j\le u_j\le(1+O(1/\log j))\rho_{j-h_j}.\quad} \tag{1}$$
The corresponding upper bound holds for the random variable $U_j/N$ with failure probability at most $\exp[-c b^{-1}N\rho_{j-h_j}/(\log j)^2]$. Only monochromatic progressions need to be enforced. Their expected number is exactly $b^{-4}$ times the original count. In particular the retained fraction is $2^{-h+O(\sqrt j)}$. A single sample can also be used: almost surely the all-scale inequalities (1) with $U_j/N$ in place of $u_j$ hold for all but finitely many $j$, by summability of the displayed failure bound.

**Ratio-one accuracy on most exponents.** All but $O(J/(\log J)^2)$ exponents in every interval $[J,2J]$ satisfy $u_j=(1+O(1/\log j))\rho_j$. At those same exponents $U_j/r(N)$ has these bounds except with the probability specified above.

**Two-sided transfer for smooth candidates.** If $f_j>0$ and $f_{j-h_j}/f_j\to1$, then
$$ \rho_j=\Theta(f_j)\iff u_j=\Theta(f_j),\qquad \rho_j\sim f_j\iff u_j\sim f_j. \tag{2} $$
This applies for example to $f_j=(1+j)^a\exp(-c j^{1/3})$, for arbitrary fixed $a,c$. The assumptions are on the proposed explicit density $f$ only. The projected extremal densities may vary irregularly. The same equivalences hold almost surely with $u_j$ replaced by $U_j/N$.

## A uniform bound for the containers

The five-term-progression hypergraph has vertex set $[N]$ and one five-element edge for every nonconstant progression. Use the Campos–Samotij container lemma in the form of Theorem 3.6 in Morris, Ortega and Rué, with parameter $q=2^{-h/4+\sqrt j}$. It gives a family $\mathcal C$ covering all independent sets, with $\log|\mathcal C|\ll q N\log N$. For each $C\in\mathcal C$ there is a collection $\mathcal G$ on $C$ covering every five-term progression inside $C$, with edges of size between 2 and 5 (discard larger members, which cannot cover a five-element edge) and $\sum_{g\in\mathcal G}q^{|g|}\le q|C|$. In particular $|\mathcal G|\le q^{-4}|C|$. We adapt their prime-grid sampling to compare with $r(\ell)$ directly, so no pre-existing smoothness inequality is needed. [Container theorem and prime-grid proof, §§3–4](https://arxiv.org/html/2607.17746v1#S3.SS2)

Set $t=\lfloor N2^{-\sqrt j}\rfloor$ and $P=\lfloor t/\ell\rfloor$. Choose a prime $v$ uniformly among those in $[P/2,P]$ and choose an independent base point $a$ uniformly in $\{0,\ldots,N-t\}$. The grid $G=a+v[\ell]$ lies inside $[N]$. For a central point $t\le x\le N-t$, each of its $\ell$ possible grid positions gives a valid distinct base point, hence $\Pr(x\in G)\ge\ell/N$. For two distinct points $x,y$, the chosen prime must divide $|x-y|$. There are at most $\log N/\log(P/2)$ such prime divisors. There are $\gg P/\log P$ eligible primes for all large $P$, by the prime number theorem. For a fixed prime there are at most $\ell$ eligible base points. Thus
$$ \Pr(x,y\in G)\ll (\ell/N)(\log N)/P. $$

For each realised grid, delete at most one point per member of $\mathcal G$ contained in $C\cap G$. What remains contains no progression and has size at most $r(\ell)$. Each cover member contains two distinct points, so taking expectations gives
$$ r(\ell)\ge (\ell/N)\left[|C|-2t-O\!\left(|C| q^{-4}(\log N)/P\right)\right]. $$
Here $P\asymp2^{h-\sqrt j}$ and $q^{-4}=2^{h-4\sqrt j}$, so the error coefficient is $O(j2^{-3\sqrt j})$. Write $s=(N/\ell)r(\ell)=N\rho_{j-h}$. Rankin's bound gives $s\ge N\exp(-O(j^{1/3}))$, so $t/s=o(1/\log j)$. Consequently, uniformly in every container and every sufficiently large $j$,
$$ |C|\le(1+o(1/\log j))s. \tag{3} $$
The only extremal input used here is the classical Rankin lower bound. [O'Bryant, long progression-free sets](https://arxiv.org/abs/0811.3057)

## Certifying the random partition

Put $p=1/b$ and $e=1/\log j$. Each $|C\cap X_c|$ has binomial law with mean at most $(1+o(e))ps$ by (3). A Chernoff upper tail at $(1+2e)ps$ is at most $\exp(-c_0 e^2ps)$. A union bound over containers and colours costs a logarithmic factor of size
$$ \log b+O(q N\log N)=o(e^2ps), $$
since $q/p\ll2^{-\sqrt j}$ and $s/N\ge\exp(-O(j^{1/3}))$. With the probability in (1), every $r(X_c)$ is at most $(1+2e)ps$. The sum of these bounds is $(1+2e)s$. The deterministic lower estimate follows by intersecting any fixed extremizer in $[N]$ with its colour classes. Also $U_j\le N$ in every event, so the failure probability makes a contribution $o(es)$ to its expectation. A progression is monochromatic with probability $b^{-4}$, since it has five distinct points. These facts give the all-scale conclusions.

## Most exponents and the candidate equivalence

Let $D(j)=-\log\rho_j$. Splitting an interval in half shows $D$ is nondecreasing. Rankin gives $D(j)\ll j^{1/3}$. On $J\le j\le2J$, each first difference of $D$ occurs at most $H=\max_{J\le j\le2J}h_j$ times in
$$ \sum_{j=J}^{2J}(D(j)-D(j-h_j))\le H D(2J)\ll J/(\log J)^3. $$
All but $O(J/(\log J)^2)$ exponents thus satisfy $D(j)-D(j-h_j)\le1/\log j$. This proves the ratio-one statement from (1).

Finally $h_j$ eventually increases by at most one at each step, and $j-h_j\to\infty$. Therefore each sufficiently large $j$ has a successor $v$ with $v-h_v=j$. The all-scale bounds give
$$ (1+O(1/\log v))^{-1} u_v\le\rho_j\le u_j. $$
Together with $f_{v-h_v}/f_v\to1$, these imply both directions of (2). No asymptotic form for $\rho_j$ is presumed in the proof. The colour-class extrema remain finite optimization problems. The construction supplies a sparser route to upper certificates and candidate tests, while the numerical order of $r_5$ remains open.

## Nearly linear total number of edges for the unknown logarithmic exponent

Choose $a(j)=\lceil j/\log j\rceil$, $h=j-a(j)$ and keep the definitions of $b,q,t,P$. Write $u^*_j$ for the normalized expectation for this choice, and $E(j)=-\log u^*_j$. The container and concentration calculations above need only $h/\sqrt j\to\infty$, $j-h\to\infty$ and $j-h\le j$. They give
$$D(a(j))-O(1/\log j)\le E(j)\le D(j).$$
Szemerédi's theorem yields $D(j)\to\infty$. The same is consequently true of $E(j)$. The indices $a(j)$ eventually run through every integer, in increasing order with repeats, and $\log a(j)/\log j\to1$. Hence, with no assumption on existence of an exponent,
$$\liminf_{j\to\infty}\frac{\log E(j)}{\log j}=\liminf_{j\to\infty}\frac{\log D(j)}{\log j},\qquad
\limsup_{j\to\infty}\frac{\log E(j)}{\log j}=\limsup_{j\to\infty}\frac{\log D(j)}{\log j}.$$
Indeed the normalized logarithms of the lower and upper endpoints have the same two limiting bounds. The same statement holds almost surely for one sampled partition per exponent, using the summable failure probabilities above.

Here $b=N^{1/4-o(1)}$. With summably high probability every colour class has $(1+o(1))N/b=N^{3/4+o(1)}$ vertices by binomial concentration. Across all colours the expected total number of retained edges is $\Theta(N^2)b^{-4}=N^{1+o(1)}$. Markov's inequality with factor $j^2$ makes the same upper bound almost sure for all sufficiently large $j$. In particular existence of a true exponent, and its value when it exists, are preserved in a sequence whose total number of constraints is nearly linear. An exact colour-class independence number is still required to evaluate this sequence.

A separate family retains information on the coefficient at a proposed exponent. For fixed $0<\eta<1$, use $h=\lfloor\eta j\rfloor$ and put $E_\eta(j)=-\log u_{j,\eta}$. Fix $\beta>0$ and take $L$ to be either $\liminf$ or $\limsup$. The same comparison and the surjectivity of $j-\lfloor\eta j\rfloor$ give
$$ (1-\eta)^\beta L_j[D(j)/j^\beta]\ \le\ L_j[E_\eta(j)/j^\beta]\ \le\ L_j[D(j)/j^\beta].$$
Thus taking $\eta\downarrow0$ recovers both extremal coefficients, including $0$ and $+\infty$. For every fixed $\eta$ the retained edge fraction is $N^{-\eta+o(1)}$.

## Necessary number of retained constraints

Let $M$ be the number of progression edges retained by any certificate formed by dropping constraints, and let $U$ be the independence number of the retained five-uniform hypergraph on $N$ vertices. This applies to every colouring above. Sampling each vertex independently with probability $t$ and deleting one vertex per surviving edge gives $U\ge tN-t^5M$ for every $t\in[0,1]$. In particular $U\le 4N/5$ implies $M\ge N/5$ by taking $t=1$. At $t=(N/(5M))^{1/4}$ rearrangement gives the exact unconditional obstruction
$$ M\ge\frac{4^4}{5^5}N\left(\frac{N}{U}\right)^4\qquad (U\le4N/5).$$
Thus certifying $U/N\le K\exp(-c j^\beta)$ requires at least $(4^4/5^5)K^{-4}N\exp(4c j^\beta)$ retained edges. For every fixed $A$, retaining $O(N(\log N)^A)$ constraints cannot certify any positive stretched-exponential exponent. The subpolynomial overhead in the preceding nearly-linear bound is essential.
