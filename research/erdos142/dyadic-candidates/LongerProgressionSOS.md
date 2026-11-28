# The arithmetic-progression obstruction through degree 2k−2

For each fixed k≥4 and every N, the Boolean degree-(2k−2) sum-of-squares relaxation of the independence number of the k-term progressions in [N] has objective between cₖN and N, with cₖ>0. Its equalities are Xᵢ²=Xᵢ and X_e=∏_{i∈e}Xᵢ=0 on every proper k-term arithmetic progression e, with all multipliers of allowed degree. For k=5 this remains a positive-density relaxation through degree eight. The true extremal density tends to zero.

Write s=k−1≥3. Begin with the moments y_I=q^|I| on independent sets and zero otherwise through size 2s, with 0<q<1/2 to be chosen. Call this initial linear functional E₀. Put σ=√(q(1−q)), ξ=q/σ, η=ξ^k and Z_i=(X_i−q)/σ. The expanded centered moment μ(U)=E₀[∏_{i∈U}Z_i] vanishes for nonempty U unless the AP edges entirely inside U cover U. This follows from toggling an uncovered vertex in its inclusion–exclusion formula. As in the elementary lower-degree construction, |μ(U)|≤2^|U| ξ^|U| and Zᵢ²=1+λZᵢ with |λ|ξ≤1. [Elementary bounded-pair-degree proof](BoundedCodegreeSOS.md)

## A finite number of completions

A set B of s distinct integers can have only Oₖ(1) completion points x for which B∪{x} is a k-term AP: any two points of B determine the progression once their positions are specified. If two different completion points x,y are specified, only Oₖ(1) choices for the entire set B are possible. In fact if distinct k-term APs share k−1 points, their common differences d,e must coincide. The common points have total span at least (k−2)lcm(d,e), bounded by (k−1)min(d,e). Thus max(d,e)/gcd(d,e)≤(k−1)/(k−2)<2. The progressions have the same step and are translates by one step. Their common set lies between the two given completion points.

Let B_{x,A} indicate that x completes the s-set A. The incidence matrix B may have unbounded row sums in N.

## Which entries of the centered matrix are large in number?

Use the moment matrix of all Z_A, |A|≤s. The diagonal is one and the constant is orthogonal to all other basis elements. If a singleton row and an s-set column form a progression, their entry is −η. These are exactly the nonzero off-diagonal entries in singleton rows. We set those entries, and their transposes, aside as the block −ηB.

All remaining nonzero off-diagonal entries have Oₖ(1) possible columns per row. Fix a row A and a potentially nonzero column J. Expanding repeated coordinates by Zᵢ²=1+λZᵢ shows that every vertex of J outside A belongs to an edge contained in A∪J. When |J outside A|≤s−1, every such edge has at least two vertices in A. All its vertices are therefore in a fixed list of Oₖ(1) possibilities.

The other case has |J|=s and J disjoint from A. The centered moment can survive only if all of A∪J is covered. Call an edge using at least two points of A a first type. It contributes a fixed candidate vertex in J since |A|<k. Every remaining edge uses one point of A and **all** of J. If an edge of each type occurs, two known points determine the latter progression and hence J up to finitely many choices. If all edges have the first type, the previous bounded list works. If all have the second type and |A|≥2, two different points of A complete J, determining it up to the finite bound above. With |A|=1 one is exactly in the incidence block set aside.

Each remaining off-diagonal entry has magnitude Oₖ(ξ^|A△J|), by the same Boolean expansion. Its support degree is bounded independently of N, so the operator norm of the entire remaining error tends to zero as q tends to zero.

## A positive correction at the highest degree

For a set U of 2s distinct elements, let T(U) be the following nonnegative integer. Sum, over all unordered partitions of U into two s-sets, the number of points completing both parts. If U is independent, add σ^(2s)η² T(U) to its raw moment y_U. If U contains a prohibited progression its raw moment remains zero. This changes only entries with two disjoint s-set indices and gives those entries the increment η² T(U) on independent unions.

The resulting increment on the s-set block equals η² BᵀB plus a symmetric error with bounded entries and bounded number of entries per row before multiplication by η². There are three cases to verify.

1. For a fixed row A and disjoint column J with independent union, the natural partition A,J contributes exactly (BᵀB)_{A,J}. In every other partition both parts meet A and one contains at least two points of A, since s≥3. These two points determine a finite list of progressions, shared completion point x and values of that part. In the other part, x together with a different known point of A determines a finite list of progressions as well. Thus there are Oₖ(1) such columns. For each, the number of partitions and completions is bounded in k.
2. If A and J overlap, an entry of BᵀB uses a completion x of A. The shared point lies in both s-sets and is different from x. It and x determine the possible progression J∪{x}, so the missing entries have bounded row support.
3. If A,J are disjoint but their union is forbidden, consider a completion x common to both. A prohibited progression using two or more points of A supplies a known point in J, which with x determines J up to finitely many choices. Otherwise a prohibited progression uses one a∈A and all of J. Its completion a differs from x, and the two-completion argument bounds J again.

The correction preserves every prescribed zero and the full truncated equalities. Take the Schur complement of the singleton identity block. Its only cross entries are −ηB, so it subtracts precisely η²BᵀB. On the remaining indices the matrix is an identity plus the two uniformly bounded-degree errors, whose combined operator norm tends to zero with q independently of N. A sufficiently small constant q=q(k)>0 proves positive semidefiniteness, and the objective is qN. The upper bound N follows already from each Boolean identity and positivity. This proof concerns maximization with the displayed equalities and makes no prescribed-cardinality assumption.

At k=3 the mixed partitions in step 1 can split two fixed row vertices one per part. The finite-neighbor argument then fails. The separate quartic proof uses a symmetric Fourier tensor to handle exactly that case.
