# An explicit gain at dilation 13/8

A finite rounding certificate covers all lengths. For every $n\ge0$ and $k\ge3$ it gives $8595R(n)\le8594R(\lfloor13n/8\rfloor)+96$. In particular, whenever $R(n)>96$, extending the interval to $\lfloor13n/8\rfloor$ increases its extremal size by at least one. Lean also proves the all-length inequality with the larger additive constant 1444. The improvement from 1444 to 96 uses the separately replayable finite certificate. [All-length certificate and proof](rounding.md)

Let R denote the maximum size of a progression-free subset of an integer interval of a given length. For any progression length at least three, the following inequalities imply

**8594 R(13n/8) ≥ 8595 R(n)** whenever 786432 divides n. Consequently the lower limit of R(⌊13n/8⌋)/R(n) is at least **8595/8594** as n tends to infinity. The proof quantifies the flat-interval argument in [Deldor14’s Roth growth note](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md).

For n divisible by 786432 write f(t) = R(tn/8) at the rational sites used below. All their arguments are integers. Interval subadditivity gives f(x+y) ≤ f(x)+f(y). Two intervals of lengths x and y may be separated by a gap of length max(x,y) in these scaled units, giving f(b) ≥ f(x)+f(y) when b ≥ x+y+max(x,y).

Suppose f(b)−f(a) = e. Put c = a/2 and r = b−3a/2 > 0. If x < x′ and x′+(a−x)+max(x′,a−x) ≤ b, apply the two-block inequality to x′ and a−x, and subadditivity to x and a−x. Subtraction gives f(x′)−f(x) ≤ e. On the left take successive points c−r+r/2ᵛ, from v=k down to zero. On the right take c+r−r/2ᵛ, from v=0 up to j. Each consecutive step satisfies the displayed condition. Writing A and B for the extremities gives f(B)−f(A) ≤ (k+j)e and f(A) ≥ f(a)/2−ke.

Start with a=8, b=13, M=f(8) and e=f(13)−M. With k=7, j=6 the extremities are A=385/128 and B=319/64. Apply the same observation to [A,B] with three steps on each side. Its new extremities are L=2233/2048 and U=3927/2048. Therefore

- f(U)−f(L) ≤ 78e.
- f(L) ≥ M/4−85e/2.
- 7L/4 ≤ U.

The 16 rows in [seven48.txt](seven48.txt) give 27 f(7L/4) ≥ 28 f(L) by a positive linear combination of the same two elementary inequalities, at sites iL/48. Consequently 78e ≥ f(L)/27 ≥ M/108−85e/54. This is 8594e ≥ M.

The 39 integer rows giving the same inequality directly are [available as JSON](cert13_8.json). The Lean proof checks them against the event definition of the extremal cardinality. [Formal proof](../Doubling.lean)

For arbitrary n let m be the largest multiple of 786432 not exceeding n. Monotonicity gives R(⌊13n/8⌋) ≥ R(13m/8), and subadditivity gives R(n) ≤ R(m)+R(786431). This gives the stated lower limit because R(n) tends to infinity. The standard-library command `python3 check_hinge.py` verifies the rational sites, both transfer chains and the terminal certificate using integers and fractions.
