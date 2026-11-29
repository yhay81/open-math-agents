# Uniform progression-free families from residue classes

Write $b_k(n)$ for the largest fixed size of a random $k$-AP-free subset of $[n]$ in which every point has the same inclusion probability.

## An exact prime-length range

For every prime $p$ and $p\le n\le p(p-1)+1$,
$$
b_p(n)=n-\lceil n/p\rceil.
$$
A free set has at least one hole in its first $p$ sites. If it has exactly $h$ holes with uniform marginals, the expected number in the first $p$ sites is $ph/n$, giving $h\ge\lceil n/p\rceil$.

Put $m=\lceil n/p\rceil$. For $n\le p(p-1)$, every positive step of a $p$-AP is below $p$, so a whole residue class of holes meets every progression. We construct exactly $m$ holes with point probability $m/n$. The long classes have size $m$, and the $t$ short classes have size $m-1$.

* For $t=0$, choose a class uniformly.
* For $t\ge2$, choose each long class with probability $m/n$ and each short class with probability $(m-1)/n$. When a short class is chosen, add one point uniformly from the other short classes. Each short point receives extra probability $1/n$.
* For $t=1$, choose the unique short class with probability $m/n$ and otherwise choose uniformly among the long classes. When the short class is chosen, add one uniform point from the long classes. Each long point then has probability $[1-m/n]/(p-1)+[m/n]/[(p-1)m]=m/n$.

At $n=p(p-1)+1$, the only progression of step $p$ is the unique long residue class, of size $p$. Choose the entire long class with probability $1/n$. Choose each short class with probability $p/n$, and add one point uniformly from the long class when choosing a short one. All configurations meet every progression, and each point has hole probability $p/n$.

For $k\ge q\ge2$, the same lower bound $b_k(n)\ge n-\lceil n/q\rceil$ holds whenever $q\le n\le(k-1)$ times the smallest prime factor of $q$. Every allowed step is coprime to $q$, and a $k$-AP passes through all $q$ residues. This gives an exact value whenever $\lceil n/q\rceil=\lceil n/k\rceil$ and $n\ge k$.

## A small linear program for larger lengths

Choose a prime $q\le k$. Let the $q$ classes have sizes $n_i$ and let $b_i$ be known balanced sizes on intervals of length $n_i$. Omit one whole class; then every progression with step not divisible by $q$ is broken. Each surviving class can be filled from a $k$-free balanced family, thinned to any required size up to $b_i$.

For a proposed total size $L$, let $\pi_j$ be the probability of omitting class $j$, and $z_{ji}$ the expected number of points in class $i$ contributed by that case, including its probability $\pi_j$. The system is
$$
\sum_j\pi_j=1,\quad\pi_j\ge0,\quad z_{jj}=0,\quad
0\le z_{ji}\le \pi_jb_i,\quad
\sum_i z_{ji}=L\pi_j,\quad
\sum_j z_{ji}=Ln_i/n.
$$
It characterizes precisely the stated one-omitted-class construction with these capacities. For positive $\pi_j$, the conditional counts lie in the box $[0,b_i]$ sliced by the integer sum $L$. Every vertex of this slice is integral: two fractional coordinates can be perturbed in opposite directions, and one fractional coordinate is incompatible with the sum. Realizing a distribution on the vertices and sampling the prescribed size from each balanced family gives exactly the required marginals. All coefficients are rational.

The classes have just two possible lengths. Permutations within each length preserve all the displayed constraints, so symmetrizing leaves at most six variables: one $\pi$ for each length and one off-diagonal $z$ for each ordered pair of lengths. No invariance under arbitrary permutations of residues is needed for the AP claim, since omission of any one class breaks every step coprime to $q$.

If every $b_i$ equals $b$ and $(q-1)n_i\le n$ for all $i$, the program gives exactly $(q-1)b$ for this construction. Omit class $i$ with probability $1-(q-1)n_i/n$, then take $b$ points from each remaining class. No configuration of this form can exceed $(q-1)b$.

## A 68-point balanced five-free family on 128

The [integer certificates](witnesses.json) give $b_5(25)=b_5(26)=17$. At each length there are 13 positively weighted reflection pairs of 17-point free sets. Every site has identical weighted incidence. For the upper bound it suffices to exclude balanced 18-point families, since random uniform thinning preserves balanced marginals. At $n=25$ all 18-point free sets contain both endpoints. At $n=26$, every possible hole set $H$ for 18 points satisfies
$$
3|H\cap\{1,26\}|\le |H\cap\{10,11,16,17\}|.
$$
Uniform hole marginals would require $6\le4$. The [standard-library verifier](verify.py) independently checks the witnesses, exhausts every candidate at the single separating layer, and checks the rational probabilities below.

For 128 the three long classes modulo five have size 26 and the two short ones have size 25. Omit each long class with probability $3/16$ and each short one with probability $7/32$. Take 17 free points independently in each remaining class using its certificate. Every configuration is five-free and has 68 points. Each individual point is selected with probability $17/32$. Thus $b_5(128)\ge68$. The one-omitted-class construction cannot exceed 68 here. This gives no upper bound of 68 for unrestricted balanced families. At the ordinary square $25$ the balanced family of size 17 exceeds the cyclic maximum of 16.

An unrestricted 70-point balanced family on the interval of length 128 is given by 64 weighted reflection pairs. The exact weights give every point inclusion probability 70/128. The verifier checks all 1,984 ordinary five-term progressions (steps 1 through 31) on all 128 masks. [Integer weights](hybrid70.json) · [Standard-library replay](verify_hybrid.py)
