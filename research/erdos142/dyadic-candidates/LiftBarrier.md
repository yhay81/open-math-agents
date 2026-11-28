# Sharp volume and positive failure probability for polynomial lifts on a torus

Fix integers $d,D\ge1$ and $k\ge D+2$. Let $G=(\mathbb R/\mathbb Z)^d$, with normalized Haar measure $\mu$, and let $B\subset G$ be measurable. A section $s:B\to\mathbb R^d$ chooses one lift of each point. A torus or real progression of degree at most $D$ is a sequence with every consecutive $(D+1)$st finite difference zero. Equivalently its terms are $P(i)=c_0+\sum_{j=1}^D\binom ijc_j$ in the respective abelian group.

**Theorem.** Suppose every length-$k$ torus progression of pairwise distinct points of $B$ becomes a real progression of degree at most $D$ under $s$. Then $\mu(B)\le2^{-Dd}$. The assertion holds for every choice of the section, including a nonmeasurable one. The ordinary coordinate lifts on $[0,2^{-D})^d$ attain equality. For a measurable section and fixed $d,D,k$, every fixed excess of volume forces a positive proportion of the full space of polynomial coefficient tuples to fail the lifting condition. An explicit reduction of this proportion to a finite multidimensional Szemerédi number is given below.

For $k=5$, the successive degree-one and degree-two integer lifts in O’Bryant's construction have box volumes $2^{-d}$ and $4^{-d}$. The theorem makes both losses sharp for the universal lifting condition, even if repeated points are excluded. Its probability estimate is for independent Haar coefficients. The individual progressions in the randomized integer transfer can have different coefficient distributions, and the estimate may become very small as $d$ increases. [O’Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/abs/0811.3057)

Hunter §5.1 already highlights the half-torsion obstruction in Behrend-type torus methods and explicitly distinguishes repeated from distinct three-term progressions. His §5.2 describes using a weaker building-block property for longer progressions. The all-degree bound here concerns exact real lifting. [Hunter, §5](https://arxiv.org/html/2401.16106v2#S5)

## Two trajectories suffice

Write $q=2^D$, $H=\ker(q:G\to G)$ and $M=|H|=q^d$. If $\mu(B)>1/M$, the overlap $X=B\cap(B-\tau)$ has positive measure for some $0\ne\tau\in H$. Otherwise the $M$ translates $B+h$ would be disjoint up to null sets and have total measure greater than one.

Put $L=\max\{k,2D+1\}$. Choose coefficients of a length-$L$ polynomial progression $x_i=P(i)$ in $X$. There are positive Haar measure many choices in $G^{D+1}$, as can be seen without a recurrence theorem. For $c_1,\ldots,c_D$ sufficiently close to zero, each offset $v_i=\sum_j\binom ijc_j$ lies in a fixed small neighborhood of zero. Translation continuity in $L^1(G)$ gives $\mu((X-v_i)\triangle X)<\mu(X)/(2L)$. The permissible set $\bigcap_{i<L}(X-v_i)$ of $c_0$ has measure at least $\mu(X)/2$. Now form

$$
 y_i=x_i+\mathbf{1}_{i\text{ odd}}\tau.
$$

Both trajectories are contained in $B$. The coefficient of $\binom ij$ of the alternating correction, for $j\ge1$, is $(-2)^{j-1}\tau$, by the binomial formula for $(1-(-1)^i)/2$ as an integer identity. It vanishes for $j>D$. Thus $y$ is also a degree-at-most-$D$ torus progression. The parameters giving coincident points within either trajectory have Haar measure zero. For $i\ne j$, and all other nonconstant coefficients fixed, a coincidence imposes one equation $(i-j)c_1=z$ on $c_1$, which has only finitely many solutions in $G$.

If all consecutive length-$k$ windows of both trajectories lift, the full real sequences $s(x_i)$ and $s(y_i)$ each have zero $(D+1)$st differences. Indeed, any $D+2$ consecutive positions fit in a length-$k$ window. By Newton interpolation each lifted sequence agrees with a real vector polynomial of degree at most $D$. Their difference vanishes at the $D+1$ distinct indices $0,2,\ldots,2D$. The real difference polynomial must vanish identically. At $i=1$ its image in $G$ is $\tau\ne0$, a contradiction. For $k=5$ and $D=1,2$ take $L=5$ directly.

In the half-open cube, each coordinate of a $(D+1)$st difference is an integer and has absolute value strictly less than $q\cdot2^{-D}=1$. The two signs of the binomial coefficients have equal total weight $q$. Every such difference vanishes, proving attainment. The overlap argument also shows that any extremal $B$ is a measurable transversal of the finite subgroup $H$ up to null sets: its $M$ translates partition $G$ up to null sets. Being a transversal is only a necessary conclusion here.

## A uniform lower bound for failures

Let $\alpha=\mu(B)>1/M$. Put $n(x)=\sum_{h\in H}1_B(x+h)$. The identities $\int n=M\alpha$ and $\int n(n-1)=M\sum_{0\ne h\in H}\mu(B\cap(B-h))$, together with nonnegative variance, give some $\tau\ne0$ satisfying

$$
\mu(X)\ge \eta:=\frac{\alpha(M\alpha-1)}{M-1}>0.
$$

The following finite bound uses the multidimensional Szemerédi theorem. Set $F=\{(\binom i1,\ldots,\binom iD):0\le i<L\}\subset\mathbb Z^D$. Choose $m$ sufficiently large that every subset of $[m]^D$ of density at least $\eta/2$ contains $b+tF$ with $b\in\mathbb Z^D$, $t$ a positive integer. This is the finite form of the Furstenberg–Katznelson theorem for the fixed pattern $F$. [Furstenberg–Katznelson, Theorem B](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ergodicsz.pdf) · [Gowers, quantitative multidimensional Szemerédi theorem](https://annals.math.princeton.edu/2007/166-3/p07)

Choose independent Haar $z,u_1,\ldots,u_D\in G$ and pull $X$ back to the grid by $v\mapsto z+\sum_j v_j u_j$. The expected density is $\mu(X)\ge\eta$. The chance of density at least $\eta/2$ is at least $\eta/2$. There are at most $m^{D+1}$ admissible pairs $(b,t)$, since $0\in F$, $b\in[m]^D$ and the first coordinate of $F$ contains $0$ and $1$, forcing $t<m$. For each fixed pair the coefficients $(z+\sum b_ju_j,t u_1,\ldots,t u_D)$ are independently Haar. A union bound yields

$$
\Pr_{c\in G^{D+1}}[P(0),\ldots,P(L-1)\in X]\ \ge\ \frac{\eta}{2m^{D+1}}.
$$

Assume now that the section is measurable. Let $p_{\rm bad}$ be the product Haar probability that $P(0),\ldots,P(k-1)$ are distinct, in $B$, and their selected real lifts fail at least one $(D+1)$st difference test. Each of the $2(L-k+1)$ windows of the two trajectories has the same coefficient law as $P$. Translating the polynomial index by an integer acts on Newton coefficients by an integer upper triangular matrix with diagonal ones. The alternating twist adds a fixed coefficient tuple. Both transformations preserve product Haar measure. A successful trajectory in $X$ outside the collision null set forces at least one bad window, hence

$$
\boxed{\displaystyle p_{\rm bad}\ge \frac{\eta}{4(L-k+1)m^{D+1}}.}
$$

For $k=5,D\in\{1,2\}$ the denominator simplifies to $4m^{D+1}$. A measurable support on which the lift works for almost every polynomial progression therefore obeys the same sharp volume cap as one on which it works for every progression.


## Even a scalar quadratic energy must identify half-periods

Let $E\ge0$, $k\ge\max(D,E)+2$ and $F:B\to\mathbb R^a$ be measurable. Suppose along every length-$k$ torus progression in $B$ with pairwise distinct points and input degree at most $D$, the **values of $F$** form a real progression of degree at most $E$. For every $\tau\in\ker(2^D)$,

$$
F(x+\tau)=F(x)\quad\text{for almost every }x\in B\cap(B-\tau).
$$

Indeed, if the measurable disagreement set $X\subset B\cap(B-\tau)$ had positive measure, take the two trajectories above with $L=\max(k,2E+1,2)$ and every $x_i\in X$. The two real output polynomials coincide at the $E+1$ even indices and consequently at $i=1$. This contradicts $x_1\in X$. The same conclusion holds if the output property is assumed for almost every coefficient tuple: all finitely many windows in the two trajectories have Haar law; the positive-probability event of finding the first trajectory in $X$ therefore contains a pair for which every window satisfies the output property.

Specialize to five input points in arithmetic progression, so $D=1$, and allow their scalar energies to be quadratic, $E=2$. For any fixed centre $c$, positive definite real symmetric matrix $A$, and any section $s$, take $F(x)=(s(x)-c)^T A(s(x)-c)$. For $\tau\ne0$ the equality $F(x)=F(x+\tau)$ holds on a null set. In the canonical unit cube split into the countably many pairs of lattice labels of the two lifts. On each piece $s(x)=x+a$ and $s(x+\tau)=x+a+b$, with $b$ a fixed nonzero real representative of $\tau$. Equality confines the canonical $x$ to an affine hyperplane normal to $Ab\ne0$. The exceptional union of hyperplanes is null independently of the choice of section. If an overlap has positive measure, remove that union and apply the two-trajectory argument to the remaining measurable set of disagreements. Thus each nonzero half-torsion overlap is null and $\mu(B)\le2^{-d}$, even for an arbitrary section. For measurable sections and $\alpha>2^{-d}$, the same two-window count proves that failure of the scalar quadratic test itself has probability at least $\eta/(4m^2)$, using the preceding grid bound with $D=1,L=5$. The usual half cube attains this because a genuinely affine sequence has quadratic energy along it. Requiring just one fixed scalar quadratic energy to have the correct degree already gives the same volume cap as lifting every coordinate. A statistic chosen after the progression, or one that actually identifies half-periods, has different hypotheses.


## A positive tolerance for the standard five-term squared norm

In the preceding $k=5,D=1,E=2$ case, use canonical representatives $x_j\in[0,1)$ and the Euclidean square $F(x)=\sum_{j=1}^d(x_j-c_j)^2$ for any fixed centre $c$. Given $\alpha>2^{-d}$, put $M=2^d$, $\eta=\alpha(M\alpha-1)/(M-1)$, and choose $m$ such that every subset of $[m]$ of density at least $\eta/4$ contains a nonconstant five-term AP. Then for independent Haar $x,v\in G$ and $P_i=x+iv$,

$$
\Pr\!\left[\begin{array}{c}
 P_0,\ldots,P_4\text{ distinct in }B,\\
 \max_{i=0,1}|\Delta^3(F(P))_i|>\eta/8
\end{array}\right]\ge \frac{\eta}{8m^2}.
$$

To prove this, fix the $\tau$ giving an overlap of measure at least $\eta$. In a coordinate translated by $1/2$, condition on all other coordinates. On the two halves of that canonical coordinate the difference $F(x+\tau)-F(x)$ is affine of slope $+1$ and $-1$, respectively. The preimage of $[-\delta,\delta]$ on each half has length at most $2\delta$. Consequently $\mu\{x:|F(x+\tau)-F(x)|\le\delta\}\le4\delta$, uniformly in the dimension and centre. At $\delta=\eta/8$ the set $X$ of overlap points with energy discrepancy strictly greater than $\delta$ has measure at least $\eta/2$. The grid argument above, now just one-dimensional Szemerédi, supplies ordinary five-term progressions in $X$ with probability at least $\eta/(4m^2)$.

Twist the odd positions by $\tau$ as before. Put $a_i=F(P_i+\mathbf1_{i\text{ odd}}\tau)-F(P_i)$. Then $a_0=a_2=a_4=0$. Its two third differences $D_0=a_3+3a_1$ and $D_1=-3a_3-a_1$ satisfy $3D_0+D_1=8a_1$. Were all four third differences of the two energy sequences at most $\delta$ in absolute value, both $D_j$ would have magnitude at most $2\delta$ and hence $|a_1|\le\delta$. This contradicts $P_1\in X$. At least one trajectory fails the tolerance test; both have the same Haar law, giving the probability stated above. In particular, on this event the five energy values cannot all lie within $\eta/64$ of the values of any single real quadratic polynomial: the absolute coefficients of a third difference sum to $8$.

## Lean scope

`LiftBarrier.lean` proves the length-five real quadratic uniqueness from three even-index values, the additive formula and both signs of the alternating third difference in every additive abelian group, and preservation of the two sliding third-difference equations on adding a four-torsion term at odd positions. It also proves the two alternating second differences used for the degree-one stage. `QuadraticEnergyTolerance.lean` gives the exact five-point stability inequality used for approximate energies and both affine formulas for the half-turn. The measure estimates, arbitrary-section argument and general-degree result above are ordinary mathematical proofs.
