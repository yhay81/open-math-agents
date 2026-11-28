# A logarithmic strengthening of the filtered triple-incidence test

Let A be a finite integer set with s>0 elements and let b be the largest size
of a three-term-progression-free subset. Suppose a random subset X of A has
expected size μs and expected number μW of unordered proper three-term
progressions. Assume μ>0. There is an absolute constant c>0 such that
\[
 b\ge c\mu s\sqrt{\frac{\log(2+W/s)}{1+W/s}}.                   \tag{1}
\]
For the affine circle filter, one may use the exact previous values
\(\mu=\prod_j |B_j|w_j\) and
\(W=\sum_{d>0}T_d\prod_j(1-2\|d\theta_j\|/w_j)_+\), where T_d counts
the triples of step d. The random set may instead come from any other filter
for which one can compute the two expectations. No independence among its
retained vertices is required.

## Bounded pair degrees

In the three-progression hypergraph every pair x<y belongs to at most three
edges. The third vertex must be one of 2x−y, (x+y)/2 and 2y−x. On a four-free
set the two outer choices are mutually exclusive, giving the stronger bound
two. Every induced subhypergraph inherits the bound.

For a three-uniform hypergraph on v>0 vertices and e edges with maximum
pair degree at most three, put d=e/v. Its independence number is at least
\[
 c_1 v\sqrt{\frac{\log(2+d)}{1+d}}.                              \tag{2}
\]
Here is the reduction to the linear case. Choose every vertex independently
with probability q=(1/4)(1+d)^(−1/3). Let V,E count surviving vertices and
edges, and let P count pairs of distinct surviving edges sharing two vertices.
The original number of such pairs is at most 3e, since each edge has three
pairs and each pair occurs in at most two further edges. Thus
\[
 \mathbb EP\le3eq^4\le 3qv/64,\qquad \mathbb EE=eq^3.
\]
In some outcome V−P−E/[4(1+dq²)]≥qv/2, by its expectation. Delete one
vertex for each surviving overlapping edge pair, ignoring pairs already
destroyed. The resulting linear hypergraph has v'≥qv/2 vertices with
e'/v'≤4(1+dq²). The Duke–Lefmann–Rödl theorem, with the elementary
constant-degree bound when necessary, gives independence at least
c₂v' sqrt(log(2+e'/v')/(1+e'/v')). This function is decreasing in e'/v'.
Since q²d is comparable to d^(1/3) for d≥1, this proves (2).
[Duke, Lefmann and Rödl, On uncrowded hypergraphs, 1995](https://doi.org/10.1002/rsa.3240060208)

## Application to filtered starts

There is an outcome X with
\[
 |X|-\#\{\text{triples of }X\}/[2(1+W/s)]\ge \mu s/2.
\]
Consequently |X|≥μs/2 and the edges per vertex are at most 2(1+W/s).
Apply (2) and monotonicity to get (1). Equivalently, if μs/b is larger than
an absolute constant, every such filter must obey
\[
 W\ge c_3s(\mu s/b)^2\log(2+\mu s/b).                           \tag{3}
\]
To invert the inequality, square (1); first obtain 1+W/s≥c₄(μs/b)²,
then substitute its logarithm back into the squared inequality.

On a four-free extremizer at a first density crossing write y=r₃(N)/N
and α=r₄(N)/N. For each filter with μα/y larger than an absolute constant,
(3) gives W/s≥c₃(μα/y)² log(2+μα/y). Thus putative counterexamples with
poor three-free extraction require this additional logarithmic excess of
triple incidences after every admissible filter. The result does not bound
W from above on extremizers. In particular the logarithmic factor alone
does not provide the positive fixed power required in H₂.
