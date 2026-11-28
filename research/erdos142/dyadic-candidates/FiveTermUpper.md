# Upper bounds for the five-term extremal number

Let $r_5(N)$ be the largest size of a subset of $[N]$ avoiding proper five-term arithmetic progressions. Write $T_5(m)=\min\{j:2^m r_5(2^j)\le 2^j\}$ for $m\ge0$. The bound below with explicit constants uses Gowers's interval theorem. The sharper polynomial growth of $T_5$ follows from the 2026 OpenAI manuscript with unspecified exponent and coefficient.

## Exponent bookkeeping in the 2026 proof

The finite-horizon closure gives absolute constants $C,A$ for $k=5$ such that an interval supporting a progression-free set of density $\alpha>0$ satisfies $\log N<C(2+\log(1/\alpha))^A$. With natural logs this gives

$$T_5(m)\le\left\lceil\frac C{\log2}(2+m\log2)^A\right\rceil,\qquad \varepsilon_5=1/A.$$

The closure bounds the number of rounds by $1+\lceil\log(2/\alpha)/\log(1+\eta_5)\rceil$. An unspecified positive $\eta_5$ costs a coefficient here. Several other inputs affect the **degree**. The triangular increment introduces $s=3$, a weight cutoff $D$, a degree bound on the fresh rank $d_0$, and unspecified polynomials for dimension, width and root-side losses. Extraction chooses a sufficiently large weight multiplier at each of at most three active steps. Three is not a value for $D$. The inverse theorem in the foundations appendix invokes Leng–Sah–Sawhney's Theorem 1.2 with a power $O_s(1)$ in the log-complexity. Their five-term-specific inverse theorem and local cubic formulation likewise state existence of an absolute exponent. Giving a numeric degree at this single input would still leave the internally composed polynomials to bound. [Triangular increment](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/01-setup.tex) · [Active weight update](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/07-extraction.tex) · [Inverse input](https://arxiv.org/html/2402.17994v3#S1.Thmtheorem2) · [Five-term version, Theorem 1.3 and Proposition 1.4](https://arxiv.org/html/2312.10776#S1.Thmtheorem3)

One portion of the exponent calculation can be made explicit in these input degrees. Use $p\asymp2+\log(1/\alpha)$ and suppose $d_0\ll p^e$, $e\ge1$. In the manuscript's dimension recurrence $H_D=d_D$, $H_i=d_i+H_{i+1}^2$, and one round takes $d_i$ to at most $d_i+d_0+H_{i+1}^2$. Across $O(p)$ rounds, both $d_i$ and $H_i$ have degree at most

$$e_i=(e+2)2^{D-i}-1.$$

Indeed $e_D=e+1$ and $e_i=1+2e_{i+1}$ dominates both accumulated losses and the within-round values of $H_i$. Now let $e_*\ge1$ bound the degree of the complete structural forecast, including path variables, and let $t\ge1$ bound the total degrees of the width-increment polynomials after eliminating intermediate schedules. Starting from $w_{D+1}=e_*$, set $w_i=1+t w_{i+1}$. The exponent of the width log at $i$ is at most $w_i$, since the increment depends on higher width logs and the fixed forecast. If $t_0$ bounds the total degree of the one-round root cost in $p$, the forecasts, and width logs, $A=1+t_0 w_1$ suffices after changing $C$. The manuscript gives no numerical values for all of $D,e,e_*,t,t_0$. The displayed expression therefore supplies a conditional lower bound for the stretched-exponential exponent. [Structural and numerical recursions and finite-horizon closure](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/08-iteration.tex)

## A coefficient-explicit unconditional threshold

For every integer $m\ge1$, let $H=2^{160(m+1)2^{8192}}$. Then

$$T_5(m)\le(5m+10)H^H.$$

To check this, use the displayed sufficient condition in the proof of Gowers's Theorem 18.2 on page 585. With $k=5$, $\delta=2^{-m}$, his uniformity parameter is $\alpha=(\delta/2)^{k2^k}=2^{-160(m+1)}$. The exponent in his increment is $E=2^{2^{k+8}}=2^{8192}$, hence $H=\alpha^{-E}$. The sufficient condition is $N^{(1/H)^H}\ge32k^2\delta^{-k}=800\cdot2^{5m}$. For $N=2^j$ it holds when $j=(5m+10)H^H$, because $2^{10}\ge800$. Every set at or above the specified density then contains a progression. This bound is completely numerical, though its growth is much faster than the polynomial bound above. At the remaining endpoint $T_5(0)=0$. [Gowers, Theorem 18.2 and its proof, p. 585](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/sz-thm-gowers-proof.pdf#page=121)

## A uniformity test for a proposed upper bound

There is a coefficient-explicit way to restrict a counterexample search to sets whose balanced functions have large four-dimensional cube counts. Let $N=2^j$, $m\ge1$, $j\ge4m+3$, and $\delta=2^{-m}$. Choose $q$ from $2N-1,2N+1$ coprime to 3. Let $I=[N]$ viewed in $G=\mathbb Z/q\mathbb Z$. If $A\subset I$ is progression-free and $|A|=\delta N$, then with normalized averages on $G$,

$$\left\|1_A-\delta1_I\right\|_{U^4(G)}\ge\delta^5/64.$$

Write $\Lambda(g_0,\ldots,g_4)=\mathbb E_{x,h}\prod_{i=0}^4g_i(x+ih)$. The generalized von Neumann inequality bounds $|\Lambda|$ by the $U^4$ norm of any one slot when the other four slots are 1-bounded. Its Cauchy–Schwarz argument applies on this group because $1,2,3,4$ are units modulo $q$. Telescoping between $1_A$ and $\delta1_I$ bounds the difference of the corresponding counts by $(1+\delta+\delta^2+\delta^3+\delta^4)\|1_A-\delta1_I\|_{U^4}$. Any modular progression lying in $I$ is an ordinary integer progression, since all adjacent differences lie in $[-N+1,N-1]$ and $q>2N-2$. Thus the count for $A$ is exactly $|A|/q^2$. The unnormalized count for $I$ is $N+2\sum_{h=1}^{\lfloor(N-1)/4\rfloor}(N-4h)\ge N^2/4$, by separating $N$ modulo four. It follows that

$$\|1_A-\delta1_I\|_{U^4}\ \ge\ \frac{\delta^5N^2/4-\delta N}{q^2(1+\delta+\delta^2+\delta^3+\delta^4)}.$$

Here $N\delta^4\ge8$, $N\ge128$, $q/N\le257/128$ and the geometric sum is at most $31/16$. Since $8(257/128)^2(31/16)<64$, the claim follows. Alternatively take a prime $2N<q<4N$ by Bertrand's postulate. This gives $\|1_A-\delta1_I\|_{U^4}\ge\delta^5/256$ with an ambient group directly matching the five-term inverse theorem. [Green–Tao, generalized von Neumann theorem and its interval corollary, Proposition 1.11 and Corollary 1.12](https://arxiv.org/pdf/math/0503014)

Consequently, to certify $T_5(m)\le j$ it suffices to force a proper five-term progression in every size-$2^{j-m}$ set with balanced cube average $\|1_A-\delta1_I\|_{U^4}^{16}\ge2^{-80m-96}$. Any larger progression-free set would contain one of the exact size. The remaining condition is a statement about structured sets. The cube test by itself gives no new upper bound for unrestricted $r_5$.
