# Additive energy forced by all long progressions

Let $p$ be the largest prime at most $k=p+g$, with $g$ fixed. Let $N=p(k-1)+s$, $0\le s\le p$, and let $A\subset[0,N)\cap\mathbb Z$ meet every $k$-term arithmetic progression in that interval. Write $t=|A|-(p-1)\ge0$ and $T=t+1$. For sufficiently large $p$ and $T\le c p$ with a sufficiently small absolute $c$, the additive energy satisfies
$$
 E(A):=\sum_{D\in\mathbb Z}|A\cap(A-D)|^2
 \gg \frac{p^4}{pT+T^2\log(2T)} . \tag{1}
$$
In particular $E(A)\gg p^3/T$ throughout $T\le p/\log p$. This forces energy of order at least $p^2\log p$ at the proposed first-break scale. All pairs used below have separation between $p^2/3$ and $5p^2/6$ on decreasing $c$. Thus (1) already holds for the sum over that positive range. It applies also to a hitting set whose every column modulo $p$ is sparse. The estimate does not itself eliminate all such sets. The proof requires only $p-1\le N/k\le p$ and $k/p\to1$.

## An exact transport identity in each residue

Fix a positive integer $e$ with $ek\le N$. Any length-$ek$ window $W$ contains one $k$-progression in each residue modulo $e$. Every residue therefore has occupancy at least one. There are at least $\lfloor(N-ek)/k\rfloor-1\ge p-e-2$ disjoint ordinary $k$-blocks in the two portions complementary to $W$. Consequently $|A\cap W|\le e+T$. The histogram vector of $A\cap W$ modulo $e$ is $\mathbf 1+w$, where $w\ge0$ and $\|w\|_1\le T$. At a boundary of $[0,N)$ the bound improves to $t$ because the complement is one interval.

Take the two such windows starting at $0,z$, for any integer $0\le z\le Z=N-ek$. Subtract their histograms. Additivity equates this difference to the difference of the histograms on $[0,z)$ and $[ek,ek+z)$. In particular, for $L_r(z)=|A\cap[0,z)\cap(r+e\mathbb Z)|$ and $R_r(z)=|A\cap[ek,ek+z)\cap(r+e\mathbb Z)|$ we have
$$
 \sum_{r\bmod e}|L_r(z)-R_r(z)|\le2T . \tag{2}
$$
The identity remains valid even if the two endpoint bands overlap.

For the rest choose $p/2\le e\le2p/3$. We have $Z\le ek$, since $N\le pk$, and $Z/k\ge p/3-1$. The full left and right bands of length $Z$ each lie in a boundary window of length $ek$. Hence each contains at most $t$ points in excess of one per occupied residue. The left band contains at least $\lfloor Z/k\rfloor\ge p/3-2$ points. It occupies at least $\lfloor Z/k\rfloor-t$ residues. Of these, at most $t$ have multiple left points, at most $t$ have multiple right points, and at most $2T$ are absent on the right by (2) at $Z$. This leaves at least $p/3-5T-2$ residues with one point $x_r$ on the left and one point $ek+y_r$ on the right.

In a residue with one point at each end, $\sum_{z=0}^{Z}|L_r(z)-R_r(z)|=|x_r-y_r|$ exactly. Summing (2) in $z$, and using its zero value at $z=0$, gives $\sum_r |x_r-y_r|\le2TZ$ over all these residues. In each pair $x_r\equiv y_r\pmod e$. If $p$ is large and $T\le cp$, the number of such residues is at least $p/4$. Since $Z\le pk$, $e\ge p/2$ and $k/p\to1$, at least $p/8$ of them satisfy $|x_r-y_r|/e\le 64T$. The corresponding physical difference is $e m$ with $|m-k|\le64T$. Each residue supplies its own ordered pair.

## Counting coincident factorizations

Let $I=[p/2,2p/3]\cap\mathbb Z$ and $J=[k-64T,k+64T]\cap\mathbb Z$. Shrink $c$ so $m\ge p/2$ on $J$. Define $\mu(D)=|\{(e,m)\in I\times J:em=D\}|$ and $r_A(D)=|\{x:x,x+D\in A\}|$. The preceding bound for every $e$ gives
$$
 \sum_D \mu(D)r_A(D)\ge |I|p/8\gg p^2. \tag{3}
$$
The second moment $\sum_D\mu(D)^2$ counts $em=fn$. For $m=n$ this has $e=f$ and gives $O(pT)$ solutions. If $m\ne n$, let $a=\gcd(m,n)\le128T$. Necessarily $e$ is a multiple of $n/a$. There are $O(a)$ possibilities in $I$ since $n\ge p/2$, each determining $f$. The total number of solutions off the diagonal is at most a constant times
$$
 \sum_{1\le a\le128T}a\big(128T/a+1\big)^2\ll T^2\log(2T).
$$
Indeed each pair $(m,n)$ is included with its full gcd in this upper estimate, and an interval of length $128T$ contains at most $128T/a+1$ multiples of $a$. Cauchy–Schwarz in (3) proves (1). On decreasing the absolute $c$ and taking $p$ large, the support of $\mu$ is contained in the claimed macroscopic interval. Also, some $D$ in this range obeys $r_A(D)\gg p/T$, directly from (3) and $\sum_D\mu(D)=O(pT)$.

## Many distinct popular differences and Sidon transversals

For every individual $e\in I$, the argument actually gives $\sum_{m\in J}r_A(em)\ge p/8$. Since $|J|\le129T$, deleting all terms with $r_A(em)<p/(2064T)$ leaves total at least $p/16$. Take just the primes $e\in I$. A positive difference $D\le N$ has at most two distinct prime factors in $I$, since the product of any three is at least $p^3/8>N$. By the prime number theorem, at least $c p/\log p$ distinct differences in $[p^2/3,5p^2/6]$ therefore have multiplicity at least $p/(2064 T)$. The total number of ordered pairs realizing those differences is at least $c p^2/\log p$. These lower bounds count actual, unweighted pairs.

More generally, suppose each macroscopic difference of $A$ as above is realized by at most $L$ ordered pairs. The single-stride estimate forces $T\gg p/L$ when $T\le cp$, while the conclusion holds automatically if $T>cp$ and $L\ge1$. Thus a Sidon set meeting every $k$-term progression requires at least $p+\Omega(p)$ points, even at $s=0$ and even if the multiplicity condition is imposed only at distances in the indicated macroscopic range.
