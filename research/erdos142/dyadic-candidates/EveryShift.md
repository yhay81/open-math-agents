# Short progressions in every small translate intersection

Write \(r_4(N)\) for the greatest cardinality of a subset of \([1,N]\) containing no four-term arithmetic progression of positive difference. Put \(\alpha=\log_7 2\). For every sufficiently large integer \(N\), there is a four-term-free set \(A\subset[1,N]\) with \(|A|\ge r_4(N)/2\) such that, for **every** integer \(1\le d\le10^{-6}N\), there are an \(s=s(d)\in\{1,2,3,4\}\) and at least \(c_1N^\alpha\) pairwise disjoint sets of the form
\[
 \{x,x+s,x+2s\}\ \cup\ \{x+d,x+d+s,x+d+2s\}\subset A.
\]
Here \(c_1=1/(6\cdot1120000^\alpha)\) suffices. In particular every such \(A\cap(A-d)\) contains that many disjoint increasing triples with a common difference at most four. The upper bound four on the step is optimal already for \(d=3\). This construction tests thinning by intersection with a translate. The relative comparison between \(r_3\) and \(r_4\) is open.

## A digital set with uniformly many pairs

Use the digit set \(B=\{0,1,2,4\}\subset\mathbb Z/7\). For each \(h=1,2,3\), the ordered digit pairs \((x,y)\) with \(y-x=h\pmod7\) are respectively \((0,1),(1,2)\), \((0,2),(2,4)\), and \((1,4),(4,0)\). Reversing gives the other three nonzero differences. A proper four-term progression in \(B\) would give three ordered pairs with the same nonzero difference. Thus the integers \(C_m\) with \(m\) base-seven digits in \(B\) are four-term-free. Indeed, reduction modulo seven forces any step to be divisible by seven, so the four low digits agree. Delete this digit and repeat.

For every \(0\le h<7^{m-1}\), there are at least \(2^{m-1}\) choices of \(u\in C_m\) with \(u+h\in C_m\). Write \(h_i\) for the digits of \(h\) and start the incoming carry at zero. At every one of the first \(m-1\) positions choose digits \(x_i,y_i\in B\) satisfying \(y_i=x_i+h_i+e_i\pmod7\), where \(e_i\) is the incoming carry. There are at least two choices, including when \(h_i+e_i=7\). Each choice has a different \(x_i\). The ordinary quotient \(e_{i+1}=\lfloor(x_i+h_i+e_i)/7\rfloor\) is zero or one. At the top \(h_{m-1}=0\), so take \(x_{m-1}=0\), \(y_{m-1}=e_{m-1}\). This removes the final carry, and the resulting ordinary integer difference is exactly \(h\). Both endpoints are in the digit set even at the ends of the range.

## Two short triples in each residue block

Write \(d=29h+r\) with \(0\le r<29\), and set \(t=\min(r,29-r)\). Use the following steps. The last column is the least absolute representative of \(r/s\) modulo 29 taken in absolute value.

| \(t\) | \(s\) | absolute normalized offsets |
|---|---:|---|
| 0 | 1 | 0 |
| 1, 2, 4 | 3 | 10, 9, 11 |
| 3 | 4 | 8 |
| 5 through 12 | 1 | 5 through 12 |
| 13, 14 | 2 | 8, 7 |

Let \(P_r=\{0,s,2s,r,r+s,r+2s\}\) in the ordinary integers, with duplicates removed. For \(r\ne0\), division by \(s\) modulo 29 and a translation identify its residues with \(\{0,1,2,a,a+1,a+2\}\), where \(5\le a\le12\). These six representatives are distinct and in \([0,14]\). A modular four-term progression there has equal consecutive integer differences, since these differences lie in \([-14,14]\), which has distinct residues modulo 29. An integer step of magnitude at most two never crosses the gap from 2 to \(a\); a larger step visits each three-site interval at most once. For \(r=0\) there are just three representatives. Thus all \(P_r\) inject modulo 29 and are cyclically four-term-free.

The block \(Q_r=29C_m+P_r\) is four-term-free. Reduction modulo 29 forces all four residues of a putative progression to agree. Injectivity gives a single representative from \(P_r\), leaving a proper progression in \(C_m\). If \(0\le h<7^{m-1}\), choose any of the anchors \(u\in C_m\) with \(u+h\in C_m\). For \(j=0,1,2\) we then have
\[
 29u+js\in Q_r,\qquad 29u+js+d=29(u+h)+(r+js)\in Q_r.
\]
This identity uses the **unreduced** integer \(r+js\), including when it exceeds 28. It has the stated difference without a boundary adjustment. The three source positions for different anchors are disjoint by reduction modulo 29. For \(r\ne0\) the translated triples use three different residues from the sources and are also pairwise disjoint. For \(r=0\), one six-point set can meet another only if the two anchors differ by \(h\). Here \(h>0\) as \(d>0\). Greedy selection discarding an anchor and its two possible neighbors retains at least one third of the anchors. Each resulting union comprises six distinct integers.

## Packing and adjoining a large set

Take 29 distinct labels \(\ell_r\) from the 32 ternary words of length five using just digits zero and one. They lie in \([0,121]\) and form a three-term-free set: reduction of the midpoint equation modulo three forces equal lowest digits, and induction finishes. Put \(W=29\cdot7^m+84\), \(G=2W+1\), and form
\[
 T_m=\bigcup_{r=0}^{28}(1+G\ell_r+Q_r).
\]
All local coordinates are in \([0,W]\). The second difference of the local coordinates of three consecutive sites is in \([-2W,2W]\). Thus any integer four-term progression projects to an arithmetic progression of labels, since the local second difference is a multiple of \(G\) with absolute value less than \(G\). The labels therefore coincide and the block excludes the progression. Since \(m\ge1\), \(T_m\subset[1,243W+122]\subset[1,10000\cdot7^m]\).

For large \(N\), choose the largest \(m\ge1\) with \(160000\cdot7^m\le N\). Then \(T_m\subset[1,\lfloor N/16\rfloor]\) and \(7^m>N/1120000\). Therefore \(d\le10^{-6}N\) implies \(\lfloor d/29\rfloor<7^{m-1}\), and the preceding estimates yield at least \(2^{m-1}/3>c_1N^\alpha\) disjoint six-point sets for every such \(d\).

Adjoin to \(T_m\) a four-term-free extremizer on \([\lfloor N/2\rfloor+1,N]\), of length \(\lceil N/2\rceil\). Its size is at least \(r_4(N)/2\) by partitioning \([1,N]\) into two halves. A progression crossing the gap has a consecutive difference greater than \(7N/16\), so it could contain at most one site of the first interval and at most two of the second. This proves both claims for the same set \(A\).

Finally, fix \(d=3\). For \(s=1\) the union consists of six consecutive sites. For \(s=2\) it contains a translate of \(\{2,3,4,5\}\), and for \(s=3\) it contains a translate of \(\{0,3,6,9\}\). No four-term-free set can realize such a pair at any of those three steps.


A stronger uniform difference estimate can replace the base-seven digit lemma. Suppose a cyclic three-term-free set in \(\mathbb Z/M\) has at least \(M\exp(-C\sqrt{\log M})\) ordered pairs at every difference. Its full preimage in \([0,2M-1]\) is four-term-free: a four-term progression would project to a constant one, and only two sites of each residue are present. Every modular pair at a difference \(0\le h<M\) lifts to a genuine pair \(u,u+h\) in the double interval, using the unique source \(0\le u<M\). With such moduli of bounded successive ratio, exactly the same 29-block argument gives \(N\exp(-O(\sqrt{\log N}))\) disjoint pairs of triples for every small shift. The independent base-seven theorem above uses only its digit count.

The required near-linear cyclic alphabet and the sharp exponent relative to r₄(N)/N are proved in [Popular pairs](PopularPairs.md).
