# A uniform rectangular estimate and an adjacent jump on every dyadic interval

Let $p=p(k)$ be the largest prime at most $k$. Uniformly over integers $1\le s\le p$ with $s/\sqrt k\to\infty$,
$$
 f(p(k-1)+s,k)\ge p+c\min\left(\frac{s^2}{k},\frac{s}{(\log k)^2}\right)
$$
for an absolute $c>0$. In particular the full $s^2/k$ term is obtained throughout $\sqrt k\ll s\le k/(\log k)^2$, where the lower endpoint condition means $s/\sqrt k\to\infty$. No condition on $k-p$ enters this estimate.

Let $w=\log k$, let $K$ be an absolute constant to be chosen large, and put
$$
 T=\lfloor s/K\rfloor,\quad R=\lceil10w\rceil+2,\quad
 R_0=\max(R,\lceil32k/T\rceil).
$$
Let $D$ be the largest power of two not exceeding $T/R$. For sufficiently large $k$ this exists since $s/\sqrt k\to\infty$. Use the powers of two through $D$ exactly as in [the polynomial-coordinate proof](PolynomialColumn.md), with $R_0$ at level zero and $R$ elsewhere. The adjacent physical polynomial comparisons contribute $O(w(\lambda+d))$ for $d$ and $2d$, with a single extra $O(R_0\lambda)$ at the first transition. Here $h=|A|$ and $\lambda=h-p+2\ge1$.

For a desired translation $0\le t\le T$, divide by $D$ first. The lower bits realize its residue modulo $D$. At level $D$ apply its own intrinsic translation by $D$ precisely $\lfloor t/D\rfloor\le2R$ times. This final cost is $O(R(\lambda+D))$, because only the final point of a run can lack a successor. There are $O(w)$ ordinary dyadic levels. The total label-family symmetric difference for every such $t$ is therefore
$$
 E\ll R_0\lambda+w^2\lambda+wD+R(\lambda+D)
 \ll (w^2+Kk/s)\lambda+s/K .
$$
The number of original undefined sites is included in this error. No comparison with modulus greater than $D$ is required.

Suppose $\lambda\le c_0\min(s^2/k,s/w^2)$. Labels of size at most $T/2$ have total mass $O(E)$ by averaging shifts $1,\ldots,T$. The nonlinear labels with larger size have total mass $O(\lambda+k\lambda/T)$ by the integer-valued difference and the total ordinary-run deficit bound in [PolynomialColumn.md](PolynomialColumn.md). For each linear slope $e<p$ every residue must be hit, and its label contains at most $h-e+1\le\lambda+2k/R_0<T/2$ sites. For a linear slope $e>p$ choose a prime divisor $q\le\sqrt k$ of $e$. The original run forces $q>R_0$. In each of the other $q-1$ residues there are $\lfloor(p-1)/q\rfloor$ disjoint progressions of $k$ terms. Thus this label contains at most $\lambda+p/q+q<T/2$ sites because $T/\sqrt k\to\infty$. The remaining labels are columns of slope $p$ with size greater than $T/2$, and they number at most $2h/T=O(k/s)=o(s)$.

The first $s$ residues modulo $p$ each contain a progression of step $p$ and require a hit. Thus $s\le O(E+\lambda+k\lambda/T)+o(s)\le O(Kc_0s+s/K)+o(s)$. Taking $K$ large and $c_0$ small gives a contradiction. Finally the minimum in the theorem tends to infinity, absorbing the additive $2$ in $\lambda$.

## The growing progression length on any large interval

Given sufficiently large $N$, let $K$ now denote the least integer $m\ge2$ with $p(m)(m-1)\ge N$. Then
$$
 \max_{j\in\{K-2,K-1\}}(r_{j+1}(N)-r_j(N))
 \gg \frac{\sqrt N}{(\log N)^2}.
$$
Indeed $N>p(K-1)(K-2)\ge p(K-2)(K-2)$, so the full rectangle at $k=K-2$ and monotonicity imply $f(N,k)\ge p(k)+c k/(\log k)^2$. At length $K$ a least-populated column modulo $p(K)$ hits all progressions and has at most $K-1$ sites, since every allowed step is smaller than $p(K)$. The Baker–Harman–Pintz estimate $m-p(m)=O(m^{0.525})$ is negligible, and $K\sim\sqrt N$. Subtraction and telescoping over the two adjacent indices prove the claim, in particular for every sufficiently large power of two $N$. [Baker, Harman and Pintz, Theorem 1](https://doi.org/10.1112/plms/83.3.532)

There is also an explicit rule, with a weaker lower bound, using only $N$, primes and an absolute threshold factor. Set $u=K-1$, $P=p(u)$ and $b=N-P(u-1)>0$. Fix a sufficiently small absolute $a>0$ and choose $j=u-1$ if $b\le au/(\log u)^2$ and $j=u$ otherwise. In the first case all allowed steps for length $u$ are at most $P$. A full column plus the starts of the at most $b$ progressions of step $P$ gives $f(N,u)\le u+b$; the full-rectangle lower bound for $u-1$ yields a jump $\gg u/(\log u)^2$. In the second case apply the rectangular estimate at $s'=\min(b,P)\ge au/(\log u)^2$ and length $u$, using monotonicity from $P(u-1)+s'$ to $N$. Both terms in the minimum are at least a fixed multiple of $u/(\log u)^4$. Since $f(N,u+1)\le u$, again neglecting $u-P$, the chosen adjacent jump is
$$
 r_{j+1}(N)-r_j(N)\gg\frac{\sqrt N}{(\log N)^4}.
$$
