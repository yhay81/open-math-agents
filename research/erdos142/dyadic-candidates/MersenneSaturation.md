# When does the disjoint-block upper bound for arithmetic progressions attain equality?

Let \(r_k(N)\) be the largest size of a subset of \([1,N]\) containing
no arithmetic progression of length \(k\) and positive common
difference. Write \(N=qk+u\), where \(0\le u<k\) and \(k\ge2\).
Every full block of \(k\) consecutive integers needs at least one
deleted point, so \(r_k(N)\le N-q\). The following finite test
decides equality for every \(k,N\). When the condition fails it gives
the strict upper bound \(r_k(N)\le N-q-1\); the remaining deficit
can depend on \(k,N\).

Call a positive integer \(q\)-rough here if it is coprime to every
integer between 1 and \(q\), inclusive. Equivalently all its prime
factors exceed \(q\), with 1 always allowed. Let \(P\) be the largest
\(q\)-rough integer at most \(k\).

| Range | Condition equivalent to \(r_k(N)=N-q\) |
|---|---|
| \(q=0\) | Always |
| \(q=1\) | \(u<k-1\) or \(k\) is odd |
| \(2\le q<k,\ u<k-q\) | \((q-1)(k-P)\le k-1-u\) |
| \(2\le q<k,\ u=k-q\) | \(k\) is \((q+1)\)-rough, or \(k-1\) is \(q\)-rough and \(q+1\) divides \(k-1\) |
| \(2\le q<k,\ u>k-q\) | \(k\) is \((q+1)\)-rough |
| \(q\ge k\) | Never |

For example \(k=10\), \(q=2\), \(u=8\) gives \(N=28\). The two holes
10 and 19 hit every ten-term progression. At \(N=29\), the same
quotient has remainder 9 and equality is impossible because 10 is
divisible by 2.

## The first \(q\) blocks

At equality, index the \(q\) holes by \(x_i\in[ik+1,(i+1)k]\),
for \(0\le i<q\). The end of the interval gives \(x_{q-1}>N-k\),
and consecutive holes differ by at most \(k\). Thus
\(t_i=x_i-ik\) is nonincreasing with \(u+1\le t_i\le k\).

For \(2\le d\le q\) take any \(d\) adjacent full blocks.
Their union partitions into \(d\) progressions of length \(k\) and
step \(d\), one in each residue. The \(d\) holes must have distinct
residues modulo \(d\). Every adjacent pair of holes fits in such a
window. None of these \(d\) divides an adjacent gap, so each gap is
\(q\)-rough. Comparing the sum of the gaps with the first and last
holes gives \((q-1)(k-P)\le k-1-u\).

If the largest possible progression step is at most \(q\), this
inequality suffices. Take holes
\[
 k,\ k+P,\ \ldots,\ k+(q-1)P .
\]
The last hole exceeds \(N-k\) by the assumed inequality and is at
most \(qk\). For any \(1\le d\le q\), every residue modulo \(d\)
occurs among the first and the last \(d\) holes. Within a residue,
consecutive holes are exactly \(dP\le dk\) apart. The first is at
most \(k+(d-1)P\le dk\) and the last is strictly greater than
\(N-k-(d-1)P\ge N-dk\). Thus each run of \(k\) successive sites
of that residue meets a hole. This proves the short-remainder row.
The earlier event note established this short-remainder criterion
using a residue-class construction. [Rectangular saturation](../candidate-prior/relative-extraction/RectangularSaturation.md)

## The additional step and the boundary remainder

For \(2\le q<k\), the only possible step larger than \(q\) is
\(q+1\). When \(u\ge k-q\) its first terms are precisely
\(1,\ldots,u-(k-q)+1\). Now \(k-1-u\le q-1\), so the inequality
already established forces either \(P=k\), or \(P=k-1\) and
\(u=k-q\).

If \(k\) is \((q+1)\)-rough, remove its \(q\) multiples. Every
admissible step is coprime to \(k\), so every progression hits a
multiple. Conversely suppose \(k\) is \(q\)-rough but not
\((q+1)\)-rough. A common prime factor of \(q+1\) and \(k\)
must exceed \(q\), so \(q+1\) divides \(k\). The last \(k-1-u\)
units up to each multiple \((i+1)k\) contain the only possible
hole in that block. Their residues modulo \(q+1\) exclude 1,
since \(k-1-u\le q-1\). This misses the extra progression
starting at 1.

In the remaining case \(P=k-1\), the endpoint inequality is tight.
All gaps equal \(k-1\), with first hole \(k\). The sole additional
progression, of step \(q+1\) starting at 1, meets a hole exactly if
\[
 (q+1)\mid(i+1)(k-1)\quad\text{for some }0\le i<q .
\]
This condition forces a common prime divisor of \(k-1\) and \(q+1\).
Since \(k-1\) is \(q\)-rough it forces \(q+1\mid k-1\).
Conversely when this holds the additional progression already hits
the first hole \(k\); smaller steps meet the displayed hole grid.

## The extreme quotients

For \(q=0\) the whole interval is free. For \(q=1\), all progressions
of step 1 pass through \(k\). A larger step first occurs when
\(u=k-1\), with the single progression \(1,3,\ldots,2k-1\).
Here \(k\) is the only common site of all step-one progressions,
so equality holds precisely for odd \(k\). Finally, if \(q\ge k\)
and \(k\ge3\), every adjacent gap would be both \(q\)-rough and
at most \(k\), hence one. The third hole would be at most \(k+2\)
and larger than \(2k\), which is impossible. For \(k=2\),
\(r_2(N)\le1\) settles this range.

At the dyadic half-square scales \(k=2q,\ N=2q^2\) with \(q\ge3\),
the test becomes primality of \(2q-1\). The specialization is
kernel-checked in [MersenneCriterion.lean](MersenneCriterion.lean).
The general proof is organized in
[MersenneSaturation.lean](MersenneSaturation.lean),
[MersenneTail.lean](MersenneTail.lean),
[MersenneEdges.lean](MersenneEdges.lean) and
[MersenneAll.lean](MersenneAll.lean).
