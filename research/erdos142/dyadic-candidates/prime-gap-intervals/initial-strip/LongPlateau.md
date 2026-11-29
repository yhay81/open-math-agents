# A long exact plateau for ordinary progression-free sets

Write $f(N,k)=N-r_k(N)$ for the minimum size of a set meeting all positive-step $k$-term progressions in $[0,N)$. Let $p$ be the largest prime at most $k$, put $g=k-p$, and write $N=p(k-1)+s$ with $0\le s\le p$. All logarithms are natural. For all sufficiently large $p$ the following hold.

* If $k=p$ and $0\le s\le p\exp(-6\sqrt{\log p})$, then $f=p+s-1$. At equality the hitting set is a full column modulo $p$ and one site in each other column of length $p$. Its number of choices is $p$ for $s=0$, and $s p^{s-1}+(p-s)p^s$ otherwise.
* If $g\ge1$, $s\ge1$ and $g^2(g+s+2)\le p\exp(-6\sqrt{\log p})$, then $f=k+s-3$, or equivalently $r_k(N)=p(k-1)-k+3$. Each minimizer contains all interior sites of a unique column with residue below $s$, has neither endpoint of that column, and contains one site in each of the other $s-1$ columns with residue below $s$. For $s\le g$ every such choice works, giving exactly $s k^{s-1}$ minimizers.

In particular, the prime formula holds simultaneously for every $s\le p^{1-\varepsilon}$ for fixed positive $\varepsilon$ and sufficiently large $p$. We use Korsky's local rigidity of long singleton runs and the rectangular version of his joining estimate. We add one final choice of modulus that forces all retained pieces onto the *same* column. [Korsky, Lemmas 2.1–2.2 and Section 3](https://arxiv.org/html/2606.01780v2)

## Growth to large pieces

Set $a=\max(1,g)$, $t=\sqrt{\log p}$, $R=\lceil a e^{1.5t}\rceil$, $G=\lceil e^{2t}\rceil$ and $L=\lceil4k/R\rceil$. We shall only need sets $A$ at or below the sizes claimed, with $h=|A|$, $\lambda=h-p+2$. The $p-1$ full disjoint ordinary blocks of length $k$ give $\lambda\ge1$. The assumptions imply uniformly that
$$
 a^2\lambda=O(p e^{-6t}),\quad a=O(p^{1/3}e^{-2t})\text{ if }g\ge1,
 \quad R=o(\sqrt p),\quad \lambda=o(k/R),\quad p\sim k.
$$
The modulus will change during growth. In each class modulo $d$, partition its coordinate list into successive full $k$-blocks and one terminal segment. There are at least $p-1-d$ full blocks altogether. Thus the total excess after reserving one point per full block is at most $\lambda+d$, and the selected points outside long singleton runs of at least $R$ blocks number $O(R(\lambda+d))$. In any $j$ successive singleton blocks the $j$ hits have distinct coordinate residues modulo $j$, since the same interval partitions into $j$ disjoint $k$-term progressions. Moreover adjacent hits differ by at most $k$ in the coordinate list. Korsky's local lemma applies for $R\gg (\log k)^{12}$. It gives a constant coordinate step in $[k-2k/R,k]$ on each such run, with physical step $d$ times the coordinate step. The assigned steps on initial ordinary runs are odd and have no prime divisor at most $R$.

For reference, start with the ordinary long runs. They give disjoint ordered piece intervals with assigned infinite progressions, minimum piece size $M=R$, and discarded mass $J=O(R\lambda)$. At each stage $M<L$, replace $M$ by $M'=\min(GM,L)$. The rectangular joining estimate is
$$
 J'\le 9J+C(GR\lambda+k/R)
$$
with absolute $C$. Here is the accounting, which will also identify exactly what the final modulus must satisfy. There are at most $2k/M$ ordered pieces. An interval assigned step $e$ with $n$ assigned sites has diameter $e(n-1)$. Their total diameter is at most $N$, so the total number of missing assigned sites is at most
$$
 N/(k-2k/R)+2k/M-(h-J)\le J+O(k/R).
$$
Take the largest power of two $d\le M/R$. It is coprime to every assigned $e$. Match a point only if it is on a long $d$-coordinate run of coordinate step $e$. If another run has step $f\ne e$, common sites are separated by at least
$$
 \operatorname{lcm}(e,df)=def/\gcd(e,f)\ge dkR/8.
$$
This uses $\gcd(e,f)\le|e-f|\le2k/R$. The two ordered systems of intervals intersect in at most $O(dk/M+\lambda+d)$ intervals over all residues, and their total length is at most $dN$. Adding short runs gives $O(R\lambda+Rd+dk/M+k/R)=O(R\lambda+k/R)$ unmatched points.

Discard pieces with at least one eighth of their size in missing sites plus unmatched points. Their mass is at most $8J+O(R\lambda+k/R)$. In each surviving piece of size $m$, each residue occurs on at least $m/(2d)$ assigned sites. Hence at least $3d/4$ residues have a matched representative. Two neighboring surviving pieces share at least $d/2$ representative residues. If their progressions differ, there is a nonsingleton full block between the representatives in each shared residue. Choose the same representative for both neighbors. The blocks charged to consecutive pairs then have disjoint interiors in each coordinate list. There are at most $2(\lambda+d)/d$ changes of progression. Merge neighboring pieces on the same progression and discard merged groups below $M'$, at a cost $O(GR\lambda+L)$. This proves the recurrence.

There are at most $t/2+O(1)$ stages, since $L/R\le O(p)$ and $G\ge e^{2t}$. Thus at minimum size $L$,
$$
 J\ll e^{1.10t}(GR\lambda+k/R)\ll (p/a)e^{-0.39t}
       =o\bigl(p/(a\log p)\bigr).
$$
Every retained slope is now $p$. Indeed, for $e<p$ every class modulo $e$ contains a $k$-AP since $N\ge k(p-1)\ge ke$. A class holds at most $h-e+1\le\lambda+2k/R<L$ sites of $A$. For a composite $e>p$, choose a prime divisor $q\le\sqrt k$. The initial ordinary run furnishing the assigned step implies $q>R$. In every class modulo $q$ there are at least $\lfloor(p-1)/q\rfloor$ disjoint $k$-APs, by partitioning the initial $kq\lfloor(p-1)/q\rfloor$ sites. Any one class therefore holds at most
$$
 h-(q-1)\lfloor(p-1)/q\rfloor\le\lambda+p/q+q<L
$$
sites, because $R=o(\sqrt k)$. This excludes $e>p$. Since $J=o(h)$, some retained piece exists, and in particular $p\in[k-2k/R,k]$.

## Choosing a final modulus

If $x=p-1$ and $p^{1/3}=o(D)$, $D=o(p)$, there is an integer $d\asymp D$ such that $x\bmod d<d/4$. If $D\ge\sqrt p/4$, put $H=\max(D,4\sqrt p)$, $u=\lfloor x/H\rfloor$, $d=\lfloor x/u\rfloor$. Then $d\sim H\asymp D$ and $x-ud<u<d/4$. For $D<\sqrt p/4$, put $F(v)=x/v$. Its derivative increases by $xD^{-2}(16/25-16/49)>1$ across $[5D/4,7D/4]$. Hence at some interior $v_0$, $F'(v_0)\equiv1/8\pmod1$. For $n=\lceil v_0\rceil$, $0\le i\le7$, Taylor's bound gives
$$
 F(n+i)=F(n)+iF'(v_0)+O(p/D^3).
$$
A translate of the eight equally spaced residues meets $[1/16,3/16]$. For large $p$, the error is below $1/32$, giving some $d=n+i\asymp D$ with $0<\{x/d\}<1/4$.

Take $D=p/R^2$. Uniformly $p^{1/3}=o(D)$, $D=o(p)$, $\lambda=o(D)$. In each of the $d$ residues there are at least $\lfloor(p-1)/d\rfloor$ full coordinate blocks. The excess over reservations is now bounded by
$$
 h-d\lfloor(p-1)/d\rfloor=\lambda-1+((p-1)\bmod d)<d/2.
$$
There are at most $2k/L=O(R)$ pieces, all of slope $p$, coprime to $d$. Apply the same matching argument once more with this $d$, without a size-growth operation. Short runs cost $O(R(\lambda+d))$. The interval count costs $O(dR+\lambda+d)$, and the wrong-slope separation again costs $O(k/R)$. Since $dR=O(k/R)$, unmatched mass is $O(R\lambda+k/R)$. Missing sites still number at most $J+O(k/R)$. Discard bad pieces as above. The total mass outside surviving pieces remains $o(p/(a\log p))$.

Here $m/d\ge L/d\gg R$, so any adjacent surviving pieces still share at least $d/2$ matched residues. There are fewer than $d/2$ nonsingleton full blocks in *all* residues combined. One common representative residue has no nonsingleton block anywhere. Its representatives lie in the same singleton run, whose matched step is $p$ in coordinate units. The two pieces consequently have identical residues modulo $p$. By adjacency all surviving pieces belong to a single column $C$, with
$$
 |A\setminus C|=o\bigl(p/(a\log p)\bigr).
$$

## Recovering the exact optimum and the number of minimizers

When $k=p$, if $x\in C\setminus A$ lies in the interval, each prime $\ell\in[p/4,p/3]$ gives a $p$-term progression from $x$ on its longer side which meets $C$ only at $x$. An outside hit $y$ accounts for at most two such primes, since each divides $0<|y-x|\le p^2$ and the product of three exceeds $p^2$. The prime number theorem gives at least $p/(20\log p)$ primes, contradicting concentration. Thus the entire column is present. Every residue $0,\ldots,s-1$ contains a progression of step $p$ and is mandatory. Counting one point in every other mandatory column gives $h\ge p+s-1$. Conversely, a whole column hits every step coprime to $p$, and the added points cover step $p$. Two entire columns would exceed the optimum. Choosing the main column and the other individual sites proves the stated counts.

When $g\ge1$, suppose an internal site $x\in C$ is absent. Place $g$ steps on its shorter side and $p-1$ on its longer side for each prime $p/(4g)\le\ell\le p/(3g)$. The shorter side has room at least $p$, the longer at least $(N-1)/2$, so these progressions fit. Depending on orientation, the index of $x$ is $g$ or $p-1$, each unique modulo $p$ among $0,\ldots,k-1$. The prime number theorem at $p/g\to\infty$ gives at least $p/(20g\log p)$ choices. Any other hit accounts for at most two since $(p/(4g))^3>2p^2\ge N$ under the stated hypothesis. This forces more off-column hits than allowed. All interior column sites belong to $A$. If $C$ has length $k$, this forces $k-2$ interior sites and $s-1$ further column hits. Otherwise it forces $k-3$ interior sites and $s$ further hits. Either way $h\ge k+s-3$.

For the opposite inequality, begin on $[0,p(k-1)]$ with the $k-2$ sites $ip$, $1\le i\le k-2$. Every progression of step $d<p$ hits residue zero. If its only known hit is an endpoint, it also hits the site $pd$ from that endpoint inward, since $k\ge p+1$ and $d\le k-2$. The only progression of step $p$ hits these sites too. Append the $s-1$ new endpoint sites as holes. This gives $h\le k+s-3$.

At equality the full budget is consumed by the forced interior and other mandatory hits, and two column interiors would exceed it. A main column of residue $r\ge s$ would have boundary margins $r$ and $p+s-1-r$ at its first and last sites. One margin is at least $p/2$, so the same prime test at that *absent endpoint* fits and contradicts concentration. Thus $r<s$. For $s\le g$, the outside margin at either endpoint is less than $g$. If a progression of step $d<p$ meets that endpoint, its index measured from that boundary is below $g$; the site $p$ indices farther inward is an interior hit, since $d\le p-1<k-1$. Hence all auxiliary site choices work, giving $s k^{s-1}$. For $g<s\le2g$, the additional inclusion–exclusion count in [CompositePlateau.md](CompositePlateau.md) also applies throughout this larger range.
