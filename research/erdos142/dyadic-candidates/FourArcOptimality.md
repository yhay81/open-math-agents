# The optimal volume with up to three intervals for a four-term curvature inequality

The same sharp bound has now been proved with a fourth arbitrary arc allowed. [Four-arc theorem and two independent certificate checks](four-arbitrary-arcs/README.md)

Let B be the union of at most three open arcs of the unit circle. Suppose f is locally integrable on B and, for a fixed positive integer M and constant c>0, every four-term circle progression remaining in B satisfies

    f(x₀)+f(x₃)−f(x₁)−f(x₂) ≥ c dist(Mθ,ℤ)²,

where θ is the common step. Then **|B|≤5/9**. Already the two arcs (0,2/9) and (4/9,7/9), with the piecewise quadratic energy given in the companion note, attain 5/9. Consequently the lower-bound coefficient 2√(2 log₂(9/5)) is optimal for a union of up to three intervals using that single curvature inequality and the shell transfer. This is an upper bound on the construction, while an upper bound of the same order for r₄ remains open. [Attaining construction](FourArc.md)

## A balanced family forces equal derivatives

Take finitely many proper circle progressions contained in B such that, counting repetitions, their two endpoints together use each site exactly as often as their two interior terms. The signed f-differences then sum to zero, so all of them vanish. Smooth f locally by convolving it with a nonnegative smooth unit-mass kernel of sufficiently small support. A slightly smaller open neighborhood of the selected sites retains the same inequality because translating all four points preserves θ. If two selected sites are in the same arc, the support can also be chosen small enough to smooth f along the whole closed subarc joining them within B. Write g=f′ for the smoothed derivative.

At any of the selected progressions, its signed difference has attained zero and is nonnegative under small variations of both base point and step. The derivatives of this signed difference in both parameters are therefore zero. Writing gᵢ=g(xᵢ), this gives

    g₀+g₃−g₁−g₂=0,                 3g₃−g₁−2g₂=0.

Hence g₀=(2g₁+g₂)/3 and g₃=(g₁+2g₂)/3. In particular

    g₀²+g₃²−g₁²−g₂² = −(4/9)(g₁−g₂)².

The identity and collapse over the finite balanced family have a [Lean verification](FourArcBalance.lean). The left sides also sum to zero over the balanced family. It follows that every one of its progressions has identical derivatives at all four sites. On the other hand, for ordinary small steps h around any point inside a smoothed arc, Taylor expansion gives 2f″(x)h²+o(h²) for the signed difference. Thus f″≥cM²/2 on every chosen subarc, so the derivative is strictly increasing along it. **Any single progression in a balanced family that uses more distinct points than there are arcs is impossible.** This argument also shows that a union of s intervals has measure at most s/(s+1): a larger set contains an entire translate of the (s+1)st roots, whose cyclic progressions of step 1/(s+1) are balanced. For s+1>4, equality of derivatives propagates around the full cycle, giving the same contradiction.

## The ninth roots force a six-site obstruction

If |B|>5/9, the average number of selected points among the nine sites x+i/9 equals 9|B|>5. Some translated grid has at least six selected sites. All 84 six-element subsets of Z/9 fall into three classes under invertible affine maps. These maps preserve circle progressions and balance. In the table a row (a,d) denotes the progression with starting residue a and step d, modulo nine.

| Selected six sites | Three balanced rows | Class size |
|---|---|---:|
| 0,1,2,3,4,5 | (0,1), (1,4), (2,1) | 27 |
| 0,1,2,3,4,6 | (0,3), (3,3), (6,3) | 54 |
| 0,1,3,4,6,7 | (0,3), (3,3), (6,3) | 3 |

Each family is balanced by direct addition. Each progression in the table visits at least three distinct sites, so two of its sites belong to the same one of the two connected components. Their derivatives would need to be both equal and strictly ordered. This contradiction proves the sharp upper bound for up to two arcs. One can also see the two obstruction types without enumerating the affine classes. If the three missing residues skip a class modulo three, an entire three-cycle is present. Otherwise there is one missing residue of each class. Their sum is 3z modulo nine, and exactly one of them equals z modulo three, so that missing point is the midpoint of the other two modulo nine. Their difference from the midpoint is a unit, showing that the complement is an affine image of six consecutive sites. [Exact orbit and balance certificate](check_four_arc_upper.py)


## Three intervals, with an exact 18-site certificate

On the 18th roots, derivatives at a selected antipodal pair agree by the balanced alternating progression. The three points of a selected translate of {0,6,12} also have equal derivatives, by its cyclic progressions. Finally all six derivatives on a translate or unit dilation of {0,2,4,6,8,10} agree: double the three rows in the first row of the ninth-root table, then use their shared vertices. There are 69 distinct sets from these three patterns and their invertible affine images.

A set of measure greater than 5/9 selects at least eleven sites of some translated 18-grid. Retain eleven, consecutively within each occupied arc by removing sites from run endpoints. If fewer than three arcs are occupied, subdivide runs to give three nonempty runs. Rotate the grid so the first run begins at zero. Each configuration consists of three positive run lengths with total eleven and three nonnegative gap lengths with total seven. Allowing zero gaps matters: two adjacent sampled sites may belong to different arcs, in which case there is no required derivative order between them. There are 45·36=1,620 configurations, including cyclic duplicates.

For each configuration merge the vertices in each of the 69 patterns that it fully contains. Along each run, the merged derivative variables must increase strictly at every adjacent step. The exact integer certificate tests for a cycle among these strict inequalities, including self-loops. All 1,620 cases contain one. As a control, at ten selected sites some configurations do allow a strict order. This proves |B|≤5/9 for up to three arcs. [Standalone enumeration and ten-site control](check_three_arc_upper.py)

## The polynomial factor is also sharp for the mean shell guarantee

For a fixed board B, multiplier M, positive curvature constant c and a fixed twice continuously differentiable energy on its open arcs, consider the following precise lower-bound procedure. Choose dimension d, a direction Θ in the d-torus and a shell of width Δ in the additive energy Σf. Certify all translations are four-free by the sufficient inequality

    2Δ ≤ c min_{1≤h≤N} Σᵢ dist(MhΘᵢ,ℤ)².

The reported guarantee is N times the Haar measure of the shell, from averaging translations. Among all such choices for the explicit two-arc board, this guaranteed size is, to constant factors and for all sufficiently large j,

    2ʲ j^(1/4) 2^(−2√(2 log₂(9/5))√j),             N=2ʲ.

No fixed smooth board on up to three arcs obeying the same curvature criterion can give a larger order through this procedure. Constants may depend on the board and its energy. This optimization concerns the guaranteed mean shell size; it does not bound the size of an exceptional translation or other ways of excluding progressions.

To prove the upper bound, partition the unit cube into qᵈ boxes, q=⌊N^(1/d)⌋. Two of 0,MΘ,…,NMΘ lie in the same box. Thus the minimum squared norm in the cutoff is at most d/q²≤4dN^(−2/d), and Δ≤2cdN^(−2/d).

Write β=|B|>0 and let ν be the law of f(X) for X uniform on B. Local Taylor expansion of the assumed inequality gives f″≥cM²/2 on each arc. The characteristic function φ of ν then satisfies |φ(t)|≤C|t|^(−1/2) for |t|≥1. For an elementary proof on each arc, omit the portion where |f′|≤|t|^(−1/2); strong convexity bounds its length by O(|t|^(−1/2)). On each remaining interval f′ is monotone and does not change sign. Integration by parts, or the first-derivative estimate, bounds the oscillatory integral by O(|t|^(−1/2)). Truncating open endpoints and then taking a limit handles unbounded derivatives there.

Near zero, |φ(t)|≤exp(−a t²) for some a>0. Indeed 1−|φ(t)|² is the expectation of 1−cos(t(Y−Y′)) for independent Y,Y′ with law ν. The event ε≤|Y−Y′|≤1/ε has positive probability for some ε>0, giving a positive multiple of t². Since f″>0 on an open arc, |φ(t)|<1 at each nonzero t. By continuity and its decay at infinity, |φ| is bounded strictly below one away from a neighborhood of zero. Integrating |φ|ᵈ gives O(d^(−1/2)) for d≥4, using the integrability of |φ|⁴ away from zero. Fourier inversion shows that ν convolved d times has a density bounded by O(d^(−1/2)). Consequently every shell has measure at most Cβᵈ Δ/√d, and

    N |shell| ≤ C N βᵈ √d N^(−2/d).

For d≤3 condition on all but the first coordinate. Strong convexity bounds the length of the preimage of any interval of width Δ by O(√Δ): split at the minimum into monotone pieces and integrate the lower derivative growth along each one. The resulting bound O(N^(1−1/d)) in fixed dimension is smaller than the displayed optimized scale.

Finally, write d₀=√(2 ln N/ln(1/β)). The exact excess of d ln(1/β)+2 ln N/d above its minimum is ln(1/β)(d−d₀)²/d. For d≤2d₀ this gives the factor √d≤√(2d₀). For d>2d₀ the excess is at least d ln(1/β)/4 and absorbs the larger square root. Since β≤5/9, this proves the claimed dyadic upper bound. The matching lower bound is the concentration and random-direction argument on the explicit board. [Construction](FourArc.md)

For unions of any number of open cells on a grid of denominator 6 through 18, the same 5/9 upper bound has separate integer certificates. [Grid proof and verification](aligned-arcs/README.md)
