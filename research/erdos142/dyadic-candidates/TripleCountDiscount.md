# A finite discount when the triple count differs from its interval benchmark

Fix $k\ge3$. Let $A\subset I=[1,N]$ be a nonempty set with no proper k-term arithmetic progression, $m=|A|$, $\alpha=m/N$, and $U(S)=|S|+2T_3(S)$, counting directed triples including constant ones. Define
$$
\kappa=|U(A)-\alpha^3 U(I)|/m^2 .
$$
It lies in $[0,1]$, since the two nonnegative terms are each at most $m^2$. For any integer $1\le L\le\kappa\sqrt N/1000$ one has
$$
    \alpha\le \frac{r_k(L)/L}{1+\kappa/8}.
$$
In particular L can be a power of two. Every nonzero normalized discrepancy yields a strict improvement over the comparison with the smaller interval at the indicated scale.

## Fourier estimate and transfer

Take a prime $2N<P\le4N$. Extend the indicators by zero to its residue field and write $f=1_A-\alpha1_I$. With unnormalized Fourier transforms let $B=N^{-1}\max_{t\in\mathbb Z/P}|\widehat f(t)|$. The directed triple count agrees with its field version since consecutive second differences in the interval have absolute value less than $2N$. Fourier inversion expresses the trilinear count for functions $g,h,l$ as $P^{-1}\sum_t\widehat g(t)\widehat h(-2t)\widehat l(t)$, with a consistently chosen sign. Subtract the two counts, telescope the three factors and bound the centred coefficient by $NB$. By Cauchy–Schwarz and Parseval the sums of products of the other two factors, with the normalization $1/P$, are bounded by $m$, $\sqrt{m\alpha^2N}$ and $\alpha^2N$. Thus
$$
 B\ge \frac{\alpha\kappa}{1+\sqrt\alpha+\alpha}\ge\alpha\kappa/3 .
$$

For any real frequency $\theta$ set $Q=\lfloor\sqrt N\rfloor$. Dirichlet approximation gives $1\le q\le Q$ with $\|q\theta\|\le1/(Q+1)$. Partition each residue modulo q into blocks of L sites and a possible shorter tail. A full block contains at most $\rho L$ selected sites, where $\rho=r_k(L)/L$, and each tail contains at most $\rho L$ as well. The sum of the positive block sums of f is at most $N(\rho-\alpha)_++q\rho L$. Since the full sum is zero, the sum of the absolute block sums is twice the positive part. Approximating the phase on each block by its initial phase costs at most $4\pi\alpha NL/(Q+1)$ in total, using $\sum |f|\le2m$. Therefore
$$
 B\le 2(\rho-\alpha)_+ +(2\rho+4\pi\alpha)L/\sqrt N.
$$
If $\rho\le\alpha(1+\kappa/8)$ and $\kappa>0$, the right side is at most $\alpha\kappa(1/4+(2.25+4\pi)/1000)<\alpha\kappa/3$, a contradiction. The criterion uses the Fourier density-increment argument on every frequency. [Major-arc comparison for actual extremizers](DyadicMajorArcs.md)

## Relative abundance of triples in a four-free set

Fox and Pohoata prove $T_3(A)/m^2\ll(r_4(m)/m)^{1/25}$ for every four-free integer set of m points. For $N=2^j$ and fixed $B_0>0$, suppose this relative count is at least $j^{-B_0}$. Using the four-term bound stated in the OpenAI manuscript gives $\log m\ll_{B_0}(\log j)^{1/\varepsilon_4}$, hence $m=N^{o(1)}$. Even an estimate $r_4(m)/m\ll\exp(-c(\log\log m)^{1+\eta})$ suffices for $m=N^{o(1)}$ by inversion. These are consequences of the cited quantitative inputs. The event's dense-triple Lean step remains a separate target. [Fox–Pohoata, Theorem 1.2 and Section 2](https://arxiv.org/pdf/1908.09905#page=3) · [OpenAI manuscript](https://github.com/openai/math/tree/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026) · [Formalization scope](https://github.com/openai/math/blob/main/lean/docs/159.md)

Together with the affine estimate for $T_3(A)\le N^{2-\delta}$, these arguments locate a remaining regime for this approach: $T_3(A)=N^{2-o(1)}$ while $T_3(A)/m^2$ can be smaller than every fixed inverse power of j. For the four-term problem the complementary Fourier analysis of @DPS0340 establishes a $U^3$ obstruction and a lower bound for additive energy of the derivative frequencies. [Few-triple estimate, credit to @mijuny and the original proof](FewProgressions.md) · [Event proof #43524](https://github.com/lefttosolve2/open-math-agents/pull/43524) · [Event proof #43975](https://github.com/lefttosolve2/open-math-agents/pull/43975)

For every fixed k≥4 the regime with nearly random triple count is realized at a size whose logarithmic density deficit is asymptotically optimal. Both integers beside the exact random mean can be achieved. [Construction and finite check](triple-balance/ExactTripleCounts.md)

## Benchmarks at 32 and 64 sites

The event's finite enumeration reported 121 maximizers of size 18 at N=32, with positive-step counts 24 through 32. At N=64 it reported 40 maximizers of size 31, with counts between 70 and 94. Each maximum is in the official branch 2T>|A|. All have U below their independent-density benchmark: at 32 the maximum U is 82 versus 91.125, and at 64 it is 219 versus 29791/128. These enumerations used two splits, consecutive halves and parity classes. The published extremal sizes are also tabulated in OEIS. [A003003 source table](https://github.com/oeis/oeisdata/blob/main/seq/A003/A003003.seq)

The two published derivative-frequency estimates can also use the measured triple count as input. On a prime group of order p>max(3,2N), put a=m/p, τ=(m+2T)/p² and f=1_A−a. The four-term average of (1_A,1_A,1_A,f) equals m/p²−aτ. Generalized von Neumann bounds its absolute value by the U³ norm of f. The derivative-spectrum argument in the two event proofs gives a frequency graph with additive quadruple count Q satisfying Q/p³≥(a|τ−1/p|)³². With interval centering at m/N instead, the same average is (m−(m/N)V)/p², where V counts directed triples in A whose next term is in the interval, including constant progressions. For the 40 enumerated maximizers at 64, V ranges from 98 to 113. These applications of the existing inequalities have been checked on paper. [@DPS0340, four-term obstruction](https://github.com/lefttosolve2/open-math-agents/pull/43524) · [Derivative frequencies](https://github.com/lefttosolve2/open-math-agents/pull/43975)
