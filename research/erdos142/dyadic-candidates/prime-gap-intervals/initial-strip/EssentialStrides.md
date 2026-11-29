# A single missing prime stride destroys the first-plateau lower bound

Let $p$ be the largest prime at most $k=p+g$, where $g\ge0$ is fixed. Let $N=p(k-1)+s$, $1\le s\le p$. Write $f_{\mathcal F}$ for the minimum size of a set hitting a specified subfamily $\mathcal F$ of the increasing $k$-progressions in $[0,N)$. For the full problem the first-plateau benchmark is $H=p+s-1$ when $g=0$, and $H=k+s-3$ when $g\ge1$.

Fix a prime $q=p-e<p$ with $1\le e\le s/3$. Every allowed common difference is less than $2q$ for all large $p$ when $s=o(p)$. For $d\ne q$ such a difference is a unit modulo $q$. Since $k\ge q$, any complete column modulo $q$ hits every progression of every allowed difference other than $q$. A shortest column contains $\lfloor N/q\rfloor$ sites. The exact quotient is
$$
 \frac Nq=k-1+e+\frac{e(g-1+e)+s}{p-e}.
$$
Thus if $s\to\infty$, $s=o(p)$, then $\lfloor N/q\rfloor\le k-1+(1/3+o(1))s$, uniformly over these primes. Omitting just the stride $q$ loses at least $(2/3-o(1))s$ against the plateau benchmark. At any $s$ where the full problem is known to have value $H$, this is an actual gap between the exact integer optima. At the proposed scale $s\asymp p/\log p$ it is an unconditional obstruction to proving the benchmark from the remaining strides, without assuming the plateau extends there.

There is a stronger lower bound on the required number of test progressions. Write $R_q(\mathcal F)$ for the residue classes modulo $q$ in which the family tests at least one progression of step $q$. Every $q$-column has fewer than $2k$ sites. All intervals of length $k$ in that column therefore have a common site. Choose a shortest complete column, then one such common site for every other tested residue. We obtain
$$
 f_{\mathcal F}\le\lfloor N/q\rfloor+|R_q(\mathcal F)|.
$$
In particular, even the conclusion $f_{\mathcal F}\ge k+3s/4$ forces at least $(5/12-o(1))s$ separate tested residues for **each** prime $p-s/3\le q<p$. At $s\asymp p/\log^A p$ with any fixed $A>0$, there are $(1+o(1))s/(3\log p)$ such primes, by the classical prime number theorem with its zero-free-region error term. Consequently at least $(5/36-o(1))s^2/\log p$ distinct progressions, and at least this many distinct stride-residue pairs, are needed. Merely testing many small strides, their prime factors, or all but one of these near-$p$ primes cannot prove the claimed lower bound.

For a quantitative average test, let $\mu$ be any probability measure on the progression family. At the same logarithmic scale some one of these primes $q$ receives total test weight at most $(3+o(1))\log p/s$. Its shortest complete column has size at most $k+(1/3+o(1))s$ and hits every test outside that stride. For uniform weight on all $k$-progressions, a given stride $q=p-e$ has exactly $N-(k-1)q=s+(k-1)e$ starts, whereas the total number is asymptotic to $p^3/2$. These are obstacles specific to the all-stride integer hitting problem. They do not bound the performance of methods that combine every critical stride.
