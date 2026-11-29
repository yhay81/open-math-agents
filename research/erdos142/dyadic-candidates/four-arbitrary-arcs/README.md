# Four arbitrary circle arcs have sharp curvature volume 5/9

Let B be a union of at most four open arcs in the unit circle. Suppose that a locally integrable f on B, a positive integer M and c>0 satisfy

    f(x)+f(x+3h)−f(x+h)−f(x+2h) ≥ c dist(Mh,ℤ)²

whenever all four terms lie in B. Then |B|≤5/9. Two arcs of lengths 2/9 and 1/3 attain equality. In particular, a fourth component cannot improve the dyadic four-term shell coefficient 2√(2 log₂(9/5))=2.60460654465…. The extremal size of an unrestricted four-free integer set may still be larger. [Attaining energy and dyadic lower bound](../FourArc.md)

## Inequalities a finite set of sampled sites must satisfy

On any compact subarcs under discussion, smooth f by convolving with a nonnegative kernel of sufficiently small support. The curvature inequality there persists because common translation preserves h. Taylor expansion at small steps gives f″≥cM²/2. Along an arc its derivative is strictly increasing. For any weighted family of progressions with positive integer weights and balanced use of endpoints and inner terms, the derivatives at the four sites of each progression agree. In fact the sum of all signed value changes is zero, while every change is nonnegative. The first derivatives of each individual signed change with respect to translation and step vanish at its local minimum. Solving these two equations and adding their squared-derivative identities over the balanced family forces all four derivatives equal. [Detailed calculation and Lean verification](../FourArcOptimality.md)

One further strict comparison may link separate arcs. If the first two terms form a positively oriented segment in one selected arc and the last two an equally long segment in a selected arc, the four-term inequality orders their secant slopes. Strict convexity places the derivative at the first site strictly below the first slope, and the derivative at the last site strictly above the last slope. This proves f′(x₀)<f′(x₃).

## The unique diagram on successively finer grids

Write n=18·2ʲ and sample a translate of the grid of n equally spaced sites. Retain exactly cₙ=5n/9+1 selected sites, consecutive within at most four assigned arcs. A diagram records successive pairs (number of retained sites, number of skipped sites). Zero gaps are allowed, because adjacent retained sites can belong to different arcs. Splitting a run into shorter pieces is always safe and forgets some derivative inequalities. Diagrams are considered up to rotation and reflection.

On the grid of size 18, every diagram on at most three pieces is excluded, and 1,797 of the 1,800 four-piece diagrams are excluded. On the 36-grid exactly one shape remains *unexcluded*. The same holds on every subsequent grid. The shape is

    (1,0), (n/3−1,0), (1,2n/9−1), (2n/9,2n/9).

For the finite bases, the verifier expands a run from its first retained site to its last using a certified subdivision. All these extra sites lie in the same arc. It checks integer balance, equates the derivatives forced equal, and verifies a cycle of strict derivative inequalities. At 36 the two parities also inherit exclusions from the 18-grid. The main checker reconstructs all 116,280 four-piece diagrams of size 21 there. A second implementation generates only the diagrams surviving the coarser tests. Grids 72 and 144 each require 43 exclusions among 44 lifts.

Here is why the lifts suffice. At size 2n we retain 2cₙ−1 sites. At least one parity has at least cₙ sites. A parity with at most three occupied pieces is impossible, by repeatedly descending to a parity above density 5/9 and applying the three-piece 18-grid certificate. Otherwise it has four positive lengths. If it has more than cₙ, trim to cₙ+1, keeping all four pieces nonempty. Reducing any nonsingleton length by one must then give the single allowed multiset at n. Two unequal nonsingleton lengths give different multisets when reduced. If instead all nonsingleton lengths were equal, the two different nonsingleton lengths after shrinking could differ by at most one. In the allowed shape they differ by n/9−1≥3. Thus the heavier parity has precisely cₙ sites. Orient it as the displayed shape. Each of the two ends of each piece can extend by zero or one fine grid step from its sampled parity endpoint. The eight binary choices give exactly 44 admissible shapes up to symmetry.

## One exact calculation for all subsequent grids

For the new fine denominator n=72t with t≥4, use sites x=a/18+j/n, a∈ℤ/18, −3≤j≤3, lying in the guaranteed runs. Use formal variables vₓ=f(x) and gₓ=f′(x)/n. The certificate uses the four-term value inequalities, equalities of g on balanced progressions, strict derivative comparisons above, and the two tangent inequalities between same-arc sites with the same a and positive separation h/n:

    vᵧ−vₓ−h gₓ > 0,     h gᵧ−vᵧ+vₓ > 0.

Every site, interval endpoint and secant displacement in units of 1/n is affine in t. Each order needed for a certificate is checked on the entire half-line t≥4 using its value at 4 and its slope. For each of the 43 excluded shapes a list of positive integer weights on the permitted inequalities has zero total coefficient at every v and g, and has positive weight on a strict inequality. These identities give contradictions at every scale. The remaining shape is the displayed one for the new denominator, completing induction.

If |B|>5/9 and there are four nonempty arcs, take n large enough that each arc contains at least two sample sites and the total exceeds 5n/9. This works since each count differs from n times the arc length by at most one. Trim sites at the ends of the runs until cₙ remain, keeping two sites per arc. The only unexcluded diagram has two singleton runs. Fewer than four arcs are handled by the three-piece argument. This proves the bound.

## Reproduction

Run `python3 verify.py` beside the certificate archive. It uses only exact integer arithmetic and the Python standard library. A second implementation works on the extracted archive with `python3 independent_base.py DIRECTORY` and `python3 independent_symbolic.py DIRECTORY/symbolic-cert-1152.json`. The filename records the discovery grid. Both checkers verify the unbounded range. Linear programming was used to discover the witnesses. [Integer verifier](verify.py) · [Certificate archive](certificates.zip) · [Run output](verification.txt) · [Independent finite checker](independent_base.py) · [Independent symbolic checker](independent_symbolic.py)

At equality the starting and ending endpoints must match as multisets modulo each sufficiently fine dyadic grid spacing. At deficit η their total matching distance on the folded circle is at most η. [Equality and stability](Equality.md)
