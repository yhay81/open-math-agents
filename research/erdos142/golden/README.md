# A finite obstruction to a flat interval for the progression extremal function

Write $r_k(n)$ for the largest size of a subset of $[n]=\{1,\ldots,n\}$ with no nonconstant arithmetic progression of length $k$, and put $F_0=0,F_1=1,F_{i+2}=F_{i+1}+F_i$.

**Claim.** There are constants $c>0$ and $n_0$ such that for every integer $k\ge3$ and every $n\ge n_0$,
$$
 r_k(\lfloor\lambda n\rfloor)\ge(1+c)r_k(n),\qquad
 \lambda=\frac{F_{102}}{F_{101}}=\frac{927372692193078999176}{573147844013817084101}.
$$
The dilation is strictly smaller than $F_{172}/F_{171}$ in Deldor14's compactness argument for $k=3$. Using its left-endpoint estimate unchanged gives the intermediate dilation $F_{110}/F_{109}$. The stronger choice uses the right endpoint of the same plateau. The gain $c$ is existential and common to all $k$. [Deldor14, *Uniform growth of the finite Roth number on exceptional scales*, pinned source](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md)

## The finite sphere

A coordinate of width $w_i$ has digit $0\le z_i<w_i$ and radix $B_i=2w_i-1$. Encode a vector by $1+\sum_i z_i\prod_{h<i}B_h$, numbering coordinates from the least significant. Its maximum is $L=(1+\prod_i B_i)/2$, since $w_i-1=(B_i-1)/2$.

| Fibonacci index $j$ | Digit widths | Energy | Encoded length $L$ | Capacity $q$ | Layer cardinality |
|---|---|---:|---:|---:|---:|
| 101 | two 26, ten 27 | 351 | 227441155210349720225 | 231843173048269749794 | 588816358569984 |
| 109 | seven 35, five 36 | 609 | 6717464548117695269870 | 6731437127058570269002 | 9474722316993536 |

The first row uses $q=\lfloor F_{102}/4\rfloor$. The second row fits in $q=\lfloor F_{109}/4\rfloor$. In both cases $L\le q$.

In coordinate $i$ put $y_i=z_i-\lfloor w_i/2\rfloor$ and $E_i(z_i)=y_i(y_i+1)/2$. Take the encodings with $\sum_i E_i(z_i)=s$ at the energy $s$ in the table. If three encodings $X,Y,Z$ satisfy $X+Z=2Y$, reduction modulo the first radix gives equality of the coordinate sums as integers, since both sums are between 0 and $B_1-1$. Subtract and divide by the radix, then repeat in the remaining coordinates. Consequently $z_i(X),z_i(Y),z_i(Z)$ have the form $p_i-d_i,p_i,p_i+d_i$. The second difference of $E_i$ on this triple equals $d_i^2$. The three total energies are equal, so $\sum_i d_i^2=0$ and all encodings coincide.

The cardinality is the coefficient of $x^s$ in $\prod_i\sum_{z=0}^{w_i-1}x^{E_i(z)}$. Exact integer convolution, cross-checked by packing coefficients in a single integer, gives $588816358569984>2^{49}=562949953421312$ for the first row and $9474722316993536>2^{53}=9007199254740992$ for the second. The included Python program recomputes the cardinalities, interval sizes, plateau iterations and dilation comparisons.

## Uniformity in the progression length

Put $R=r_k$. Subadditivity follows by splitting an interval. The two-block bound $R(2a+b-1)\ge R(a)+R(b)$ for $a\ge b\ge1$ follows by putting optimizers in $[0,a-1]$ and $[2a-1,2a+b-2]$. Any crossing progression of at least three terms has both a gap of size at least $a$ and an adjacent pair lying inside a block.

For integer $v,w\ge1$, the digit product gives $R(2wv)\ge R(w)R(v)$. Take $x+2wy$ with $x$ and $y$ in zero-based optimal sets of lengths $w$ and $v$, respectively. Each low-coordinate second difference of a progression is a multiple of $2w$ and has absolute value at most $2w-2$, hence vanishes. Both coordinate lists are then integer progressions of length $k$. A nonconstant coordinate list would give a forbidden progression in its own digit set, including after reversal if its step is negative. This proves the product inequality for this $k$.

If the uniform claim failed, we could choose integers $N\to\infty$ and $k_N\ge3$ with $R_N(\lfloor\lambda N\rfloor)/R_N(N)\to1$, where $R_N=r_{k_N}$. By subadditivity $R_N(\lfloor tN\rfloor)/R_N(N)$ is bounded on each compact interval independently of $k_N$. For $0<\delta\le1/4$ and $N\ge1/\delta$, the change over distance at most $\delta$ is bounded by
$$
 \frac{R_N(\lceil\delta N\rceil)}{R_N(N)}
 \le\frac{1}{R_N(\lfloor1/(4\delta)\rfloor)}
 \le\frac{1}{r_3(\lfloor1/(4\delta)\rfloor)}.
$$
The first inequality uses the digit product and $2\lceil\delta N\rceil\lfloor1/(4\delta)\rfloor\le N$. The last denominator tends to infinity as $\delta\downarrow0$, since sets of powers of two are 3-term-free. Diagonal extraction on the rationals and this modulus give a continuous nondecreasing, locally uniform subsequential limit $f$.

We have $f(1)=1$, $f(\lambda)=1$, $f(x+y)\le f(x)+f(y)$, and $f(x+y+\max(x,y))\ge f(x)+f(y)$. The last two inequalities follow from the interval bounds by passing to the limit. Changes of a bounded number of sites have size $O(1)/R_N(N)\le O(1)/r_3(N)$, tending to zero.

If $f=H$ on $[a,b]$ with $3a/2<b<2a$, then $f=H/2$ on $[2a-b,b-a]$. Indeed, for an interior $z$, subadditivity and the lower bound with $z,a-z$ give $f(z)+f(a-z)=H$. The strict inequality $a+\max(z,a-z)<b$ lets us increase $z$ a little while the lower bound still gives a sum at most $H$. Monotonicity forces right constancy. Applying right constancy to $a-z$ and the same equality gives left constancy. The interval is connected, $a/2$ is its midpoint, and continuity includes the endpoints.

Let $j=101$ and $u=1/F_j$. Starting from $[F_ju,F_{j+1}u]$ with value 1, the rule takes Fibonacci endpoints with indices $i,i+1$ to indices $i-2,i-1$. At each odd $i=j,j-2,\ldots,5$ the endpoint ratio is strictly between $3/2$ and 2. After $(j-3)/2=49$ steps, $f(2u)=2^{-49}$. The original right endpoint has value $f(\lambda)=1$. Since $4q\le F_{j+1}$, monotonicity and the digit product give
$$
 R_N(\lfloor\lambda N\rfloor)
 \ge R_N(q)R_N(\lfloor2uN\rfloor)
 \ge r_3(q)R_N(\lfloor2uN\rfloor).
$$
Divide by $R_N(N)$ and take the limit to obtain $1\ge r_3(q)2^{-49}$. The first sphere row contradicts this.

With $j=109$ the same argument takes 53 steps. The second row satisfies $4q\le F_{109}$, so the original left endpoint $f(1)=1$ already yields the contradiction. The rationals satisfy $F_{102}/F_{101}<F_{110}/F_{109}<F_{172}/F_{171}<\varphi$, by the Fibonacci recurrence or exact cross-multiplication and Cassini's identity.

Run `python3 check_golden.py` for the finite arithmetic. The compactness and plateau arguments above are mathematical proofs. The replay verifies their finite inputs.
