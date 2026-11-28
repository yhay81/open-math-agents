# A uniform lower bound for progression-free sets when the interval doubles

Let $r_k(n)$ be the largest size of a subset of $\{1,\ldots,n\}$ containing no $k$-term arithmetic progression with positive common difference. For every $k\ge3$ and every integer $n\ge0$,

$$
137\,r_k(2n)\;\ge\;160\,r_k(n).
$$

For three-term progressions the multiplier $160/137$ improves the multiplier $7/6$ in @Deldor14’s doubling proof by $1/822$. The result is a uniform lower bound on growth across one doubling. The asymptotic formula in Erdős problem 142 remains open. [Earlier doubling proof](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md) · [Kernel-checked theorem](../Doubling.lean)

## Proof

Write $R=r_k$. For $a\ge b\ge1$, place an extremal set for length $a$ in the first $a$ sites, leave $a-1$ sites empty, then place an extremal set for length $b$ in the next $b$ sites. A progression meeting both intervals would have a consecutive gap of at least $a$. Since it has at least three terms, another consecutive pair lies in the same interval, at distance at most $a-1$. This proves $R(2a+b-1)\ge R(a)+R(b)$. Restricting an extremizer to two adjacent intervals also gives $R(a+b)\le R(a)+R(b)$. The two-block construction is the one in the earlier doubling proof.

Fix $n$ and use the integer grid lengths $q_i=\lfloor in/54+1/2\rfloor$. Two rounding properties turn the interval inequalities into a finite certificate.

* When $i+j=54$, we have $q_i+q_j\ge n$, including half-integer ties. Hence $R(q_i)+R(q_j)\ge R(n)$.
* When $i\ge j$ and $c=2i+j$, the integer $2q_i+q_j-1$ is at most $cn/54+1/2$, so it is at most $q_c$. The separated intervals give $R(q_c)\ge R(q_i)+R(q_j)$. When $q_j=0$, monotonicity and $R(0)=0$ give the same inequality.

The 26 rows in the certificate each specify one of these inequalities and a positive integer weight. Adding them cancels every intermediate value. Only the coefficients $-160$ at $i=54$ and $137$ at $i=108$ remain. Those two indices evaluate to $n$ and $2n$ for every integer $n$. [Integer weights](cert54.json)

## Replay

Run `python3 verify54.py` in this directory to check the indices, coefficients and cancellation with exact arithmetic. The Lean file independently checks the rounding, the packing of actual extremizers and the final linear combination. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. [Python verifier](verify54.py) · [Lean setup](../README.md#replay)
