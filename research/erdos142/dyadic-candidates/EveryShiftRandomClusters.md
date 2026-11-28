# A cyclic four-term-free set with many pairs of short triples at every shift

There is an absolute \(c>0\) such that for every sufficiently large
prime \(p\) there is a cyclic four-term-free set \(B\subset\mathbb F_p\)
with the following property. For each \(r\ne0\) there is one
\(s\in\{1,2,3,4\}\) and at least \(c p^{1/3}\) pairwise
vertex-disjoint unions
\[
 \{x,x+s,x+2s\}\ \cup\ \{y,y+s,y+2s\},\qquad y-x=r\pmod p .
\]
Both triples lie in the ordinary digit range \([0,p-1]\), without
wrapping. At \(r=0\) the same multiplicity holds with identical
source and target triples. More locally, for a fixed \(0<\lambda<1\),
one may require at least \(c(1-\lambda)p^{1/3}\) vertex-disjoint
unions with \(y-x=r\) an *ordinary* integer for every
\(1\le r\le\lambda p\), for sufficiently large \(p=p(\lambda)\).
All these conclusions hold for the same \(B\). The generating short
triples can themselves be made vertex-disjoint over the entire set.
They can also be partitioned into prescribed colours, as detailed
below.

## The safe step for each pair

Write \(D_b=\{0,1,2,b,b+1,b+2\}\). Over the rationals, it contains a
proper four-term progression exactly when
\[
        |b|\in\{1/2,1,3/2,2,3,4\}.
\]
Indeed two progression slots use one triple, hence their difference
fixes the step to a member of
\(\{a/v:a\in\{-2,-1,1,2\},1\le v\le3\}\).
For integer \(b\ge5\) the gap between the triples exceeds two,
while the step is at most two. The four positive exceptional
integers directly give a progression. For noninteger \(b\),
the four points lie in two classes modulo one. A nonintegral
step must have fractional part \(1/2\), since three consecutive
classes would otherwise be distinct. It follows that
\(b\equiv1/2\pmod1\) and the step has absolute value \(1/2\):
the two integer slots are two steps apart and differ by at most two.
Aligning the two half-integral points against 0,1,2 gives
\(|b|=1/2\) or \(3/2\). An integral step in this noninteger case
stays inside a single three-point class and is impossible.

For \(p>64\), the cyclic bad values are precisely the reductions
of the same list with signs. In a cyclic witness give each of the
four points a containing triple. Two in the same triple force a
step \(a/v\) with \(0<|a|\le2\), \(1\le v\le3\). Comparing a point
from each triple shows \(vb\equiv t\pmod p\) for an integer
\(|t|\le2v+3|a|\le12\). After multiplying the whole progression
by \(v\), lift the six possible sites to the integers
\(0,v,2v,t,t+v,t+2v\). Any two successive selected lifts have
difference congruent to \(a\), with absolute lift error at most
\(|t|+2v+|a|\le20<p\). They therefore already form an integer
progression. The converse follows by reducing the explicit rational
witnesses, whose steps remain nonzero.

Let \(D\) denote the rational bad list with signs. In successive
intersections the positive elements of \(D\cap2D\) are
\(1,2,3,4\); after intersection with \(3D\) only 3 remains,
and \(3\notin4D\). Doubling clears all denominators in these
four lists and gives integers of absolute value at most 32.
Consequently the intersection stays empty modulo every \(p>64\).
For each \(r\) choose \(s\le4\) such that \(D_{r/s}\) is cyclically
four-term-free. For \(r\ne0\) the two triples are disjoint:
overlap would give \(r/s\in\{\pm1,\pm2\}\), all bad.
This also recovers the necessity of allowing four steps, since
\(r=3\) fails for \(s=1,2,3\).

## A conditional estimate for sparse random clusters

For each pair \((z,s)\in\mathbb F_p\times\{1,2,3,4\}\), independently
select the cluster \(C(z,s)=\{z,z+s,z+2s\}\) with probability
\(\rho=c_0p^{-1/3}\), where \(c_0>0\) is a sufficiently small
absolute constant. Take \(B\) to be the union.
Condition on the event \(G\) that \(B\) is four-term-free and no two
distinct selected clusters share even a single point. This event has
positive probability, since selecting no clusters gives a permissible
outcome. The second condition ensures that the clusters eventually
selected form a vertex partition of \(B\).

A bad witness specifies a proper ordered four-term progression and
one generating cluster for each of its four points. Its four
assigned clusters need not be distinct. Its occurrence requires
selecting all distinct assigned clusters. Use a second kind of bad
witness for each pair of distinct clusters with a common site;
its occurrence requires selecting both clusters. Fix one safe candidate
pair of clusters, and call the event that both are selected \(T\).
The sum of the conditional probabilities, given \(T\), of bad
witnesses using at least one of the two assigned clusters is at
most
\[
                  C\rho + C p\rho^3 .
\]
Here and below a single physical site has at most twelve choices
of a generating cluster. If two positions of the bad progression
are assigned to the forced clusters, those two sites and their
indices determine the progression in \(O(1)\) ways. If two
positions are assigned to the same non-forced cluster, the common
difference is one of \(O(1)\) small rational slopes. A forced
site and its index then determine the whole progression in
\(O(1)\) ways. In both cases the safe pair contains no four-term
progression, so at least one further independent selection is
necessary. The remaining case assigns just one site to a forced
cluster, and the other three to distinct non-forced clusters.
There are \(O(p)\) possibilities and each requires three further
selections. Each forced cluster meets at most 36 choices of a
second cluster, since it has three sites. The two forced clusters
are disjoint for every nonzero shift, so each additional overlap
witness needs an independent further selection and contributes
at most \(C\rho\) in total. This proves the bound. Choose \(c_0\) and then \(p\)
so that the bound is at most \(1/2\).

For a fixed shift and its chosen step, take a list of candidate
pairs with pairwise disjoint sets of *cluster-selection variables*.
If \(D_0\) requires that any collection of other pairs of this list
be absent, then
\[
                      \Pr(T\mid G,D_0)\ge \rho^2/2 .
\]
To see this, let \(G_0\) exclude just the bad witnesses not using
the two forced variables. Both \(G_0\) and \(D_0\) are independent
of \(T\), and \(G\subset G_0\). Given \(T\), exclusion of incident
bad witnesses is a decreasing event in the remaining independent
bits, as is \(G_0\cap D_0\). Two decreasing events under independent
bits are positively correlated: condition inductively on the last
bit, and use that their conditional expectations move in the same
direction. The preceding union bound therefore gives
\(\Pr(G\mid T,G_0,D_0)\ge1/2\). The ratio of the numerator and
denominator of the desired conditional probability yields the
claim. No lower bound on \(\Pr(G)\) is needed.

## Multiplicity, boundaries and ordinary differences

For cyclic \(r\ne0\), consider the pairs with starts \((x,x+r)\)
of the chosen step. At most \(4s\le16\) starts are lost by requiring
both ordinary triples to stay inside the digit range. Each surviving
pair conflicts with at most two others in cluster variables, so a
greedy matching retains \(n\ge(p-16)/3\) candidates.
For the ordinary difference \(1\le r\le\lambda p\), use instead
\(0\le x\le p-1-r-2s\) and \(y=x+r\), which leaves a matching
of size at least \((p-r-8)/3\).

For any subset of \(j\) candidates in a matching, the conditional
probability that all are absent is at most \((1-\rho^2/2)^j\) by
the previous part. Let \(X\) count the successful pairs. Mark
each candidate independently with probability \(1/2\). Averaging
the absence bound over the markings gives
\[
            \mathbb E[2^{-X}\mid G]\le(1-\rho^2/4)^n.
\]
Markov's inequality yields
\(\Pr(X<n\rho^2/8\mid G)\le\exp[-(1/4-(\log2)/8)n\rho^2]\).
Apply this to the cyclic and ordinary matching lists and take a union
bound over fewer than \(2p\) lists. For each fixed \(\lambda<1\) the
total failure probability tends to zero. By definition of the event
\(G\), different selected clusters have disjoint physical supports,
including when their step labels differ. Thus the successful pairs
in each matching are already vertex-disjoint. For shift zero use
the source triples already obtained at shift one.

In particular the same argument works when \(p-r\ge
C p^{2/3}\log p\), for a sufficiently large absolute \(C\).
At each such ordinary shift the guaranteed number is
\(c(p-r)p^{-2/3}\). The construction gives a short-triple
obstruction for shifting a four-term-free set. The density
comparison between the unrestricted extremal functions
\(r_4(N)\) and \(r_3(N)\) is a separate assertion.

## A simultaneous colour partition

Fix the admissible uncoloured collection above and independently
give each selected cluster one uniform label in \(\{1,\ldots,K\}\).
Since the full collection has disjoint supports, this partitions
both clusters and physical sites. For each nonzero shift and each
successful pair in its matching, the probability of a specified
ordered pair of source and target colours is \(K^{-2}\). For distinct
pairs in that matching these events are independent. A binomial
lower-tail estimate and the union bound over at most \(2pK^2\)
choices give all the following properties simultaneously.

* For every cyclic nonzero shift, each ordered pair of colours has
  at least \(c p^{1/3}/K^2\) disjoint witnesses, provided
  \(p^{1/3}\ge C K^2\log(2pK)\).
* For the ordinary shift \(r\), the count is at least
  \(c(p-r)p^{-2/3}/K^2\) for every ordered pair of colours whenever
  \(p-r\ge C K^2 p^{2/3}\log(2pK)\).
* At shift zero, each single colour contains at least
  \(c p^{1/3}/K^2\) disjoint triples, taking source triples at cyclic
  shift one with that prescribed source colour.

The step remains a function only of the shift in these statements.
In particular every colour class has witnesses at every cyclic
shift, and witnesses in distinct colour classes use disjoint sites.
For fixed \(K\) the colour partition changes only the constants.
