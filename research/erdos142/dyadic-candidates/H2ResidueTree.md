# An adaptive residue-tree certificate for three-term extraction

Let A be a finite set of integers. At each non-singleton node v of a finite
partition tree choose an odd modulus q_v≥3, independently of the choices
at other nodes. Partition its elements by their residue modulo q_v.
Within each child residue r one may then recenter and pass to the integer
coordinate (x−r)/q_v. Continue until every leaf set is three-term-free.
The moduli and the depth are unrestricted; choosing any odd modulus larger
than the diameter gives singleton leaves.

On the occupied child labels at v form a three-uniform hypergraph G_v.
Its edges are exactly the triples of distinct labels realized by the three
terms of some true progression in the current node. Every true progression
either stays inside one child or gives such an edge: for odd modulus,
if the first two residues differ, the three residues are distinct unless
twice their nonzero difference vanishes, which is impossible. No carry
condition on digits above v is needed.

Give each free leaf its cardinality as weight b_v. Recursively set
\[
 b_v=\max_{I\text{ independent in }G_v}\sum_{r\in I} b_{vr}.
\]
Then b_root vertices of A can be selected without a three-term progression.
Induct from the leaves and take the unions of the child witnesses. Any
cross-child progression would give a forbidden edge in the selected labels.
In particular the certificate can be computed exactly once the tree and the
realized cross-child edge lists are given; it applies to non-product sets
and can select different labels in different subtrees.

For a readily checked bound let χ_v denote the fractional chromatic number
of G_v, using χ_v=1 for a node without an edge. At each visited node choose
an independent set of child labels from a distribution with every individual
label included with probability at least 1/χ_v. Such a distribution follows
by normalizing an optimal fractional coloring, using the empty independent
set for any unused mass. Independent choices over nodes yield
\[
 \alpha_3(A)\ge \sum_{x\in A}\exp[-H(x)],\qquad
 H(x)=\sum_{v\text{ strictly above the leaf of }x}\log\chi_v.      \tag{1}
\]
Thus a failed extraction forces a vertexwise obstruction for every adaptive
tree: for every t>0 the proportion of x with
H(x)≤log(|A|/α₃(A))−t is at most e^(−t).

With ternary splitting there is just one possible cross-child edge.
Write v(x) for the number of ancestors of x that actually contain a proper
three-term progression whose step is nonzero modulo three in those local
coordinates. Then χ_v equals 3/2 at precisely those nodes and is one
elsewhere. In particular
\[
 \alpha_3(A)\ge\sum_{x\in A}(2/3)^{v(x)}.
\]
The local-step test uses the current rescaled coordinates, so its successive
ancestors probe the distinct 3-adic valuations of progression differences.
For a four-term extremizer put α=|A|/N. If a fixed positive fraction of its
vertices have v(x)≤(1−η)log(1/α)/log(3/2), then
r₃(N)≥cNα^(2−η), giving a strict relative exponent on such extremizers.
No argument here proves this depth condition on arbitrary extremizers.

For an explicit non-product example take A_J={3^i,4·3^i,7·3^i:0≤i<J}.
At the root only residues 0 and 1 occur. The 0 child rescales to A_(J−1);
the 1 child rescales to {0,1,2}. Induction shows that every four-term
progression is absent and the only proper three-term progressions are the J
displayed triples. They realize all step valuations from 1 through J, while
every vertex has exactly one dangerous ancestor. The bound yields 2J
selected points, which is exact since these J triples are disjoint.
