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

## Exact optimum of the one-omitted-class construction with unrestricted inner sets

Individual classes can use differently biased subsets at different sizes. Their biases can cancel in the final law. In the present interval this raises the one-omitted-class optimum to **69**. A state specifies the length of the omitted class and the multiset of the four surviving sizes at each of the two class lengths. The [69-point certificate](factor69.json) chooses a random state. Within each class length, assign the specified sizes to the actual residues by a uniform random permutation, including the zero slot when present. Choose an inner set from the locally listed masks of its length and size, with probability proportional to the listed weight, then reflect with probability one half. The certificate matches the local total weights to the expected slot multiplicities and gives exactly 69/128 at each site. [Exact rational replay](verify69.py)

For the sharp upper bound, assign nonnegative reflection-symmetric weights to the sites of each class. On 25 sites the weights sum to 333 and the maximum weight of a five-free subset is 228. On 26 sites the corresponding numbers are 3496 and 2386. Dividing by these maxima, every occupied class contributes at most one. If at most four classes are occupied, uniform marginals imply
$$
\frac L{128}\left(2\,\frac{111}{76}+3\,\frac{1748}{1193}\right)\le4,
\qquad L\le\frac{23211008}{331695}<70.
$$
The [integer verifier](verify70.py) lists the weights and exhausts the two small weighted independence problems. The same argument gives $L\le dn/\sum_i\chi_f(H_i)$ whenever at most $d$ classes are occupied and the allowed sets in class $i$ are independent in $H_i$.

## An unrestricted balanced 70-point family

Combining the one-omitted-class sets with independently rechecked dense masks from the concurrent finite search gives **$b_5(128)\ge70$**. The mask pool comes from the event team's current 71-, 72-, and 73-point witness files. A linear program over the reflected incidence vectors finds 64 positively weighted pairs. Its basic solution was reconstructed over the rationals. The released proof requires only the [64 reflection pairs](hybrid70.json) and the [standard-library verifier](verify_hybrid.py), which checks all 1,984 ordinary five-term progressions in each actual set, the size, the sum of the probabilities, and exact marginal $70/128$ for each of the 128 sites. Run `python3 verify_hybrid.py hybrid70.json` from this directory. This proves a lower bound on the ordinary interval and shows that every equally balanced 70-point family includes some sample meeting all five residues.

The unrestricted lower bound rises to **71** through another 64 weighted reflection pairs. Each of the 128 actual sets has cardinality 71, contains no five-term progression, and the weights give every site inclusion probability exactly 71/128. [71-point family](hybrid71.json) · [Direct verification](verify_hybrid.py). The fractional chromatic numbers of the individual 25- and 26-site classes are exactly 111/76 and 1748/1193. [Primal and dual verification](verify_fractional.py) · [Rational covers](fractional.json)

For periods from 2 to 46, allowing a different cyclic five-free residue mask for each sample and arbitrary deletion within the selected fibers still cannot yield a uniformly balanced 72-point distribution. [Short-period obstruction](short-periods/README.md)

An independently verified rational cover by sets of different sizes gives uniform expected size at least 71.284 after pointwise thinning. [Mixed-size weights](mixed-probe.json) · [Exact checker](verify_mixed.py)
