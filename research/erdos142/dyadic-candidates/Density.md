# Multiplicative restrictions on the dyadic density deficit

Fix $k\ge3$. Write $r=r_k$, $L=\log 2$, and $D(j)=\log(2^j/r(2^j))$. All logarithms are natural. The propositions below are elementary consequences of interval bounds and existing density estimates.

## Exact dyadic inequalities

Partitioning $[2n]$ into two intervals gives $r(2n)\le2r(n)$. Monotonicity gives $0\le D(j+1)-D(j)\le L$. A no-carry product gives $r(2mn)\ge r(m)r(n)$ for $m,n\ge1$. Indeed use $x+2my$ for zero-based coordinates in optimal sets. The low second difference is divisible by $2m$ and has magnitude at most $2m-2$. On a progression all low-coordinate and then all high-coordinate second differences vanish. Each nonconstant coordinate progression, including its reversal, is forbidden. Consequently
$$
 \max(D(i),D(j))\le D(i+j)\le D(i+j+1)\le D(i)+D(j)+L .
$$
These inequalities imply bounded upward increments for the deficit. They do not supply a bounded reverse error.

## A reverse product bound fails for the actual extremal function

Szemerédi's theorem gives $D(j)\to\infty$ for each fixed $k$. Behrend's lower bound gives $D(j)=O(\sqrt j)$ since $r_k\ge r_3$. For $k\ge5$ the explicit Rankin bound $r_k(N)\ge N\exp(-38(\log N)^{1/3})$ gives $D(j)\le38(jL)^{1/3}$ for $j\ge1$. The latter finite, uniform bound was proved by @weizj99 and independently kernel-checked in the live event. [Szemerédi (1975)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27132.pdf) · [Behrend (1946)](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

**Proposition.** Suppose $D(j)\to\infty$ and $D(j)=O(j^\alpha)$ for $0<\alpha<1$. There are increasing integers $j_s$ and positive $\eta_s\to0$ such that for every integer $m\ge j_s$,
$$
 D(m)\le (1+\eta_s)(m/j_s)^\alpha D(j_s).
$$
Consequently, with $n_s=2^{j_s}$, simultaneously for every integer $t\ge2$,
$$
 \frac{r(n_s^t)}{r(n_s)^t}
 \ge \left(\frac{n_s}{r(n_s)}\right)^{t-(1+\eta_s)t^\alpha}.
$$
In particular $r(n_s^2)/r(n_s)^2\to\infty$. A reverse bound $r(n^2)\le C_k r(n)^2$ cannot hold even on every sufficiently large dyadic length.

For the proof, fix $\eta_s>0$ tending to zero. On a tail starting beyond the previous index the sequence $D(m)/m^\alpha$ has a finite, positive supremum. Choose $j_s$ on that tail within a factor $1+\eta_s$ of this supremum. Every later $m$ satisfies the displayed inequality. Substitution at $m=tj_s$ and exponentiation prove the claim. For the unbounded square ratio alone the weaker input $D(j)=o(j)$ suffices: an eventual bound $2D(j)-D(2j)\le C$ iterates to $D(2^\ell j)\ge2^\ell(D(j)-C)+C$, forcing $D(j)\le C$ as $\ell\to\infty$.

**Excluding multiplicative candidates.** Along the same dyadic $n_s$, the ratios $r(ab)/(r(a)r(b))$ tend to infinity uniformly for all integers $a,b\in[n_s,2n_s]$. Monotonicity and $r(2n)\le2r(n)$ bound every such ratio below by $r(n_s^2)/(4r(n_s)^2)$. The assertion also holds in $[n_s,4n_s]$ with 16 in the denominator. If an eventually positive $g$ satisfied $g\asymp r$, the ratio $g(ab)/(g(a)g(b))$ would differ from this one by at most constant factors. Thus no such candidate can obey $g(ab)\le Cg(a)g(b)$ on all sufficiently large coprime pairs. The pairs $(n_s,n_s+1)$ already suffice. Even a comparison asserted only for distinct primes fails, since Bertrand's postulate provides separate primes in $(n_s,2n_s)$ and $(2n_s,4n_s)$ for large $s$.

For $k=3$ these square, full-box, and consecutive-coprime conclusions have also been checked by the Lean kernel for the upstream function. The source first identifies the one-based extremum with Mathlib's zero-based Roth number, then applies Mathlib's Roth and Behrend theorems. The three endpoint declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The all-length proof above uses the classical Szemerédi theorem. [Lean source](RothDefect.lean) · [Kernel audit](RothAudit.md)

**Frequency refinement.** For any $\alpha<\beta<1$ let $n_h=2^{2^h}$. The set of indices $h$ on which
$$
 \frac{r(n_h^2)}{r(n_h)^2}\ge
 \left(\frac{n_h}{r(n_h)}\right)^{2-2^\beta}
$$
has lower natural density at least $1-\alpha/\beta$ among *the indices $h$*. On a sufficiently late tail $D(2^h)>0$. All increments of $\log D(2^h)$ are nonnegative, and their sum up to $H$ is at most $\alpha H L+O(1)$. Each failing index contributes more than $\beta L$. This proves the frequency estimate.

A separate application of telescoping gives local near-linearity on most dyadic exponents. For fixed positive integer $h$, or $h=h(J)\ge1$, and any $\delta>0$,
$$
 \#\{1\le j\le J:D(j+h)-D(j)>\delta\}
 \le hD(J+h)/\delta .
$$
This is $o(J)$ if $h=o(J^{1-\alpha})$ and $\delta$ is fixed. Bounded periodic increments of nonzero average, for example, are incompatible with the true sublinear deficit. A bounded additive oscillation of the deficit itself is invisible to an order-of-magnitude formula.

## Independent models satisfy the interval inequalities

Here is a family of integer-valued functions obeying all three exact inequalities used above, including the two-block inequality on arbitrary interval lengths. It illustrates the freedom left by these restrictions.

Take any nonnegative increasing concave $h:[0,\infty)\to[0,\infty)$ with $h(0)=0$ and Lipschitz constant at most $\delta=1/32$. For $x\ge1$ set
$$
 K=\log32,\quad Q(x)=x\exp[-h((\log x-K)_+)],\quad S(n)=\lceil Q(n)\rceil,\qquad S(0)=0 .
$$
Then $S$ is integer-valued, nondecreasing, and $1\le S(n)\le n$ for $n\ge1$. With $\rho=1-\delta$, for $y\ge x\ge1$,
$$
 (y/x)^\rho\le Q(y)/Q(x)\le y/x .
$$
The upper bound also says that $Q(x)/x$ is nonincreasing. Thus $Q(a+b)\le Q(a)+Q(b)$, and ceilings preserve this bound.

For the digit product, put $u=(\log x-K)_+$ and $v=(\log y-K)_+$. Then $(\log(2xy)-K)_+\le u+v+K+L$. Concavity with $h(0)=0$ implies subadditivity of $h$, so $Q(2xy)\ge 2^{1-6\delta}Q(x)Q(y)$. For integer $x\le32$ we have $S(x)=Q(x)=x$. Otherwise $Q(x)\ge32$ and $S(x)\le(33/32)Q(x)$. Since $2^{1-6\delta}>(33/32)^2$, the exact inequality $S(2xy)\ge S(x)S(y)$ follows.

For the two-block inequality take $a\ge b\ge1$ and $T=2a+b-1$. If $T\le32$ then $S(T)=T\ge a+b$. Otherwise $a\ge12$ and $Q(a)\ge12$. Put $s=b/a$. Since $T/a\ge3/2+s$ and $Q(b)/Q(a)\le s^\rho$,
$$
 Q(T)-Q(a)-Q(b)
 \ge Q(a)\big[(3/2+s)^\rho-1-s^\rho\big]
 \ge Q(a)\big[(5/2)^\rho-2\big]>2 .
$$
The bracket decreases on $0<s\le1$. For the last bound $\rho\ge7/8$ and $(5/2)^{7/8}>11/5$. Rounding gives $S(2a+b-1)\ge S(a)+S(b)$. These models also agree with all the dyadic inequalities displayed above. Their initial values have been chosen for a short rounding argument and differ from the true small extremal numbers.

For example $h(t)=A((1+t)^\gamma-1)$ with $0<\gamma<1$ and sufficiently small $A>0$ satisfies the hypotheses. Different $\gamma$ give pairwise distinct asymptotic orders because the ratio of the resulting $S(n)$ tends to zero or infinity. Even at a fixed $\gamma$ consider
$$
 h_\pm(t)=(1+t)^\gamma[A\pm\varepsilon\sin(\log(1+t))]-A .
$$
For $A>0$ sufficiently small, then $\varepsilon>0$ sufficiently small relative to $A,\gamma$, both functions are increasing, concave and $1/32$-Lipschitz. Indeed, writing $v=1+t$, their first derivatives are $v^{\gamma-1}[\gamma A+O_\gamma(\varepsilon)]$ and their second derivatives $v^{\gamma-2}[-\gamma(1-\gamma)A+O_\gamma(\varepsilon)]$. Their difference changes sign with unbounded amplitude. The two model ratios thus have liminf zero and limsup infinity, even on dyadic lengths (successive phases $\log(1+jL-K)$ have gaps tending to zero). Their deficits need not be regularly varying: the phase in the ratio $D(2j)/D(j)$ is shifted by $\log2$, producing distinct subsequential limits.

The models can satisfy any pair of coarse power-type density envelopes leaving $\gamma$ strictly between the two exponents. They are independent comparison functions, constructed without the actual extremal numbers. Their coexistence isolates the additional information an explicit matching formula would need beyond monotonicity, interval splitting, digit multiplication, and a broad exponent range.
