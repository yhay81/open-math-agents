# Linear curvature cost for four-progression-free sets near the extremal size

For a finite set \(S\) of integers, start at a vertex \(y\). Whenever \(y-d,y+d\in S\) for some \(d>0\), choose such a step, then move to one of these two endpoints with equal probability. Allow the controller to use the entire history and to stop at any time. Let \(V_S(y)\) be the largest expected number of moves. This is the correct dual quantity for scalar functions having strictly positive midpoint curvature at every proper three-term progression.

**Theorem.** There are absolute constants \(c_1,c_2,c_3>0\) such that for every sufficiently large \(N\) a four-progression-free \(S\subset[1,N]\) satisfies
\[
 |S|\ge c_1r_4(N),\qquad
 |\{y\in S: V_S(y)\ge c_2 N\}|\ge c_3 |S|.
\]
In particular its mean lifetime and its optimal uniform curvature cost are both at least a constant times \(N\). This construction tests a proposed method for comparing \(r_3\) and \(r_4\). It does not decide that comparison.

## The control problem and midpoint curvature

All finite-horizon expected times obey a common bound: if \(S\subset[a,b]\), the stopped martingale has conditional squared increments at least one whenever it moves, so the expected number of moves up to any horizon is at most \((b-a)^2\). Monotone convergence gives the same bound on the full expected time. Finite-horizon iteration starting from zero therefore converges to a finite function \(V\), zero on vertices without a proper midpoint representation, satisfying
\[
 V(y)=1+\max_{d>0:\,y\pm d\in S}\frac{V(y-d)+V(y+d)}2
\]
on the other vertices. The finite choice set permits passage to the limit. Every infinite-horizon policy is bounded above in expectation by this limit by truncation, and the supremum over finite-horizon policies gives the reverse inequality.

For a real function \(F\) with \(F(y-d)+F(y+d)-2F(y)\ge2\) on every progression, \(W=\max_S F-F\) is nonnegative and satisfies \(W(y)\ge1+(W(y-d)+W(y+d))/2\). Finite-horizon induction gives \(W\ge V\). Conversely \(F=-V\) satisfies the required inequalities. The extreme vertices offer no move, so \(\min V=0\). Thus \(\max V\) equals the minimum possible oscillation of \(F\), and even the minimum mean deficiency \(\mathbb E_S[\max F-F]\) equals \(\mathbb E_S V\). If the oscillation were small, bins of width one would give three-progression-free subsets. The theorem shows the expense of imposing this curvature condition on the entire set.

## An explicit finite set with two recurrent states

For \(k\ge1\) put
\[
 T_k=\{0,1\}\ \cup\bigcup_{i=0}^k
 \{1+3\cdot2^i,\ 1-5\cdot2^i,\ 12\cdot2^i,\ -10\cdot2^i\}.
\]
These \(4(k+1)+2\) points are distinct. The positive terms on the first ray are \(1\bmod3\) and on the third are \(0\bmod3\); the negative terms on the second ray are \(1\bmod5\) and on the fourth are \(0\bmod5\). Its endpoints are \(-10\cdot2^k,12\cdot2^k\).

We verify that the infinite union \(T\) is four-progression-free. First,
\[
 K=\{0\}\cup\{3\cdot2^i,-5\cdot2^i:i\ge0\}
\]
is four-progression-free. In a putative progression divide all terms by two as long as they are even; even members of \(K\) remain in \(K\) after division. If the step is even, the reduced terms are all odd, whereas \(K\) has just two odd points. If the step is odd, its two odd terms differ by twice an odd number, incompatible with both being \(3\bmod8\).

Every point of \(T\) congruent to \(0\bmod8\) belongs to \(K\), and every point congruent to \(1\bmod8\) belongs to \(1+K\). Indeed the rays from zero have coefficients \(12=3\cdot4,\,-10=-5\cdot2\) and are always even. The rays from one are odd except for their initial terms \(4,-4\), both \(4\bmod8\). If any three out of four successive progression residues lie in \(\{0,1\}\bmod8\), they are equal: the three integer representatives \(0,1\) would otherwise have nonzero linear interpolation defect of absolute value at most three at three locations among \(0,1,2,3\). The defect is divisible by eight. Two of their locations are consecutive, so the step is zero modulo eight. Thus the four integer terms are all in \(K\) or all in \(1+K\), which was excluded.

In the remaining case the progression has two points outside residues zero and one. The entire exceptional set is
\[
 E=\{-20,-19,-10,-9,-4,4,7,12,13\}.
\]
Its diameter is 33, so the step has size at most 33. With two exceptional points the full progression lies in \([-86,79]\). The intersection of \(T\) with that window is
\[
 -80,-79,-40,-39,-20,-19,-10,-9,-4,0,1,4,7,12,13,24,25,48,49 .
\]
Testing each pair \(x<y\) in this list gives no pair with both \(2y-x,3y-2x\) on the list. The linked standard-library verifier performs this small integer check, and also checks every possible residue and common difference modulo eight. [Exact verifier](check_trap.py)

From 0 move to \(-4\) or \(4\); from 1 move to \(-10\) or \(12\). These are the first points on a pair of rays based at the *other* recurrent state. From the point \(r+c2^i\) with \(i<k\) choose the endpoints \(r\) and \(r+c2^{i+1}\). Stop when level \(k\) is reached. In each excursion one move enters the ray, followed by at most \(k\) fair choices. The probability of reaching the last level is \(2^{-k}\); on failure the process reaches the other recurrent state. Both states have the same expected lifetime by this policy's symmetry. Each excursion costs on average \(1+\sum_{i=0}^{k-1}2^{-i}=3-2^{1-k}\) moves. Hence its expected total cost from either recurrent state is exactly
\[
                      3\cdot2^k-2 .
\]
This lower bound is already linear in the diameter \(22\cdot2^k\).

## Transfer to an arbitrary extremizer

Put \(L=\lfloor(N-1)/14\rfloor\) and choose the largest \(k\) with \(22\cdot 2^k\le L\). Then \(2^k>L/44\). Translate \(T_k\) by \(h=10\cdot2^k\) into \([0,L]\). Its first recurrent state is now \(h\). If \(A\subset[0,L-1]\) is any four-progression-free set of size \(r_4(L)\), put
\[
 C=6L+A,\qquad S_0=(h+T_k)\cup C\cup (2C-h).
\]
The three blocks lie in \([0,L],[6L,7L],[11L,14L]\); their widths are at most \(2L\). Each is four-progression-free. A progression meeting two or more blocks has two consecutive terms in different blocks, so its common difference has absolute value at least \(4L\). It has at most one term in each block, which rules out four terms. Thus \(S=1+S_0\subset[1,N]\) has the required avoidance property.

From any \(y\in C\) choose the two endpoints \(h,2y-h\). With probability \(1/2\) this reaches the first recurrent state, where the controller can use the policy above. Hence all \(r_4(L)\) points of \(C\) have lifetime at least \((3\cdot 2^k-2)/2\). For large \(N\), one has \(N\le15L\), so a partition into 15 intervals yields \(r_4(N)\le15r_4(L)\). Also \(|T_k|=O(\log L)=o(r_4(L))\), since even a maximal three-progression-free set of size \(m\) covers \([0,L-1]\) by its own vertices and at most \(3\binom m2\) possible third points. Consequently \(|S|=(2+o(1))r_4(L)\), and the vertices of \(C+1\) form a fraction \(1/2-o(1)\) of \(S\).

Combining this with the standard Behrend lower bound gives \(\delta=|S|/N\ge\exp[-O(\sqrt{\log N})]\). The theorem rules out every uniform bound by a fixed power of \(1/\delta\) on the oscillation or on the mean deficiency for the full set. Deleting the logarithmically many points in the recurrent construction can destroy this particular obstruction; it gives no corresponding lower bound after such a deletion. [Behrend bound and references, O'Bryant, introduction](https://arxiv.org/abs/0811.3057)

For a carry-free product, the controlled lifetime has an exact additive formula and a concentration bound guarantees large progression-free slices. [Product formula and positive extraction result](ProductExtraction.md)
