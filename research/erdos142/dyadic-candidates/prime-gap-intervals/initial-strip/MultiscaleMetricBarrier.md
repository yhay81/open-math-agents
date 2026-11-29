# A sharp obstruction to summing the polynomial-label discrepancies

The dyadic polynomial comparison controls families of integer coordinate sets $W_L^j$ by two quantities. At stride $d_j=2^j$, translation by $d_j$ has total symmetric difference $O(\lambda+d_j)$. Passing from level $j$ to $j+1$ changes the families by $O((\lambda+d_j)\log n)$, for $n$ sites and excess parameter $\lambda$. The following construction shows that summing the errors over $\asymp\log n$ levels incurs a genuinely necessary second logarithm if using just those inequalities. It also has few original runs, ordered physical intervals, and monotone relabelling of each physical site at most once.

Fix integers $m\ge 4$ and $K\ge 1$, and set
$$
 \lambda=2^m,\qquad B=K m\lambda,\qquad n=mB.
$$
Partition $[0,n)$ into $m$ consecutive slabs of length $B$, indexed by $0\le i<m$. Split slab $i$ into $2^{m-i}$ consecutive intervals of length $K m 2^i$, assigning a different label to every such interval across the entire board. At dyadic level $j$ replace the labels of all slabs $i<j$ by a single common label, carrying the same integer coordinate. The other slabs keep all their original labels. Write $W_L^j$ for the integer sites carrying label $L$ at that level, allowing empty families. Put $\mathcal D(X,Y)=\sum_L |X_L\mathbin\triangle Y_L|$.

* Initially the total number of runs is $\sum_{i<m}2^{m-i}<2\lambda$. Each original run has length at least $Km$. Thus $K$ can accommodate any fixed logarithmic cutoff.
* For $j<m$, the exact adjacent-level discrepancy is $\mathcal D(W^j,W^{j+1})=2B$, since every one of the $B$ sites of slab $j$ changes its label and all other sites agree.
* For every $0\le j\le m$, the merged prefix costs at most $2d_j$ in $\mathcal D(W^j,W^j+d_j)$. Each interval from an unmerged slab contributes at most $2d_j$, giving the total
$$
 \mathcal D(W^j,W^j+d_j)\le 2d_j+2d_j\sum_{i=j}^{m-1}2^{m-i}
 <2d_j+4\lambda .
$$
* Every original label has length at most $B/2$. In particular $\mathcal D(W^0,W^0+B)=2n$. The translation $B$ is only $Km$ final-level strides. The same original labels remain below the scale $B/2$ even if one has access to every intrinsic multiple at any level, with the usual cost at most the multiple times its one-stride bound.

Here $\log n\asymp m$, $\lambda\asymp_K n/(\log n)^2$, and $B\asymp n/\log n$. With fixed $K$, the accumulated adjacent discrepancies are exactly $2mB=2n$. A universal bound of order $o(\lambda(\log n)^2)$ for this transport error, or an inference of initial concentration at translation scale $B$ from the displayed metric hypotheses, is therefore impossible. The obstruction persists with fixed disjoint change sets, single relabelling per site and a final family consisting of one interval. These families satisfy the abstract metric constraints only. Their labels are not required to be evaluations of integer-valued polynomials at common physical sites, or to hit any arithmetic progressions. Any improvement for the actual progression problem must use extra structure, for example cross-stride algebra or the simultaneous mandatory near-$p$ strides in [EssentialStrides.md](EssentialStrides.md).
