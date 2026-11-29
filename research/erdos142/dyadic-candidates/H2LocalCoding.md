# A width bound at the square-root density scale for parallel triples

At the first three-term crossing N, write y=r₃(N)/N=2^(−m). Fix δ>0 and D≥1. For all sufficiently large m the simultaneous local feasibility theorem of [the six-site argument](H2LocalObstruction.md) holds throughout the stronger range

    6 ≤ t ≤ c_D y^(−(1+δ)/2).

This includes the strict short-triple richness inequality with factor four, the density condition 4|A|³≥N², and violations at every displacement of the bound 1+F(d,s)≤DN y^(1+δ). The same moment sequence supports width-t Sherali–Adams and degree-six SOS in the displayed original Boolean encoding. The improvement from the sixth to the second power comes from repeating the same variable in each of three nearby positions.

## Twenty-nine short residue patterns

Let b=⌊N/8000⌋, W=29b+40 and G=2W+1. Use 29 distinct integers ℓᵣ≤121 chosen from the five-digit ternary words on digits 0,1. They form a three-free set. For r=0,…,28 put z=min(r,29−r). Set s=1 for z=0 or 5≤z≤12, s=3 for z=1,2,4, s=4 for z=3 and s=2 for z=13,14. The set of actual integer offsets Pᵣ={0,s,2s,r,r+s,r+2s} injects modulo 29 and its residues have no nonconstant cyclic four-term progression. For r=0 it has three sites, otherwise six. [Residue proof and earlier construction](EveryShift.md)

Take high variables Y₀,…,Y_{b−1} with the corrected four-term moments at q=c₀/t from the six-site argument. Every physical variable at a site of the form

    1 + Gℓᵣ + 29i + a,       0≤i<b,   a∈Pᵣ,

is replaced by Yᵢ, and all other physical variables by zero. This is a well-defined Boolean substitution. Inside each block the offsets inject modulo 29 and all local coordinates are between 0 and W. The 29 blocks are disjoint, and their largest site is ≤1+121G+W≤N for all sufficiently large N. The cardinality variable becomes exactly 171∑ᵢYᵢ. Any four-term progression using only those sites projects to a single label, since the local second differences have absolute value ≤2W<G. Inside that label, the cyclic test forces a single offset, and the four distinct high indices form an ordinary progression. Thus every required edge monomial vanishes with all allowable multipliers. Positivity through degree six is preserved by the Boolean substitution.

A physical cylinder of order at most t pushes forward to zero or to a high-index cylinder of no larger order. Its mass is zero if its fixed-one support contains a high-index edge. For each d≤N/10⁶, put h=⌊d/29⌋, r=d mod 29 and use the spacing s prescribed for r. In block r every 0≤i<b−h contributes the start 1+Gℓᵣ+29i with six-point indicator YᵢYᵢ₊ₕ, interpreted as Yᵢ when h=0. There are at least b/2 candidates. Under any positive-mass cylinder with at most t−6 pins, all but O(t²+1) of these translates extend its fixed-one support freely and avoid fixed zeros, by the mixed-progression count for a one- or two-site shape. Since t=N^o(1), a fixed proportion of all b terms have conditional moment ≥c q². The remaining monomials are nonnegative by the cylinder bounds. Hence the localized F inequality has left side at least c′Nq² times the cylinder mass.

The r=0 block contributes one unit triple at each of its b starts. Its square in T₁² counts all b² ordered pairs of these indicators. Successively adjoining two previously unpinned singletons gives conditional expectation at least c′N²q². The same three-singleton argument handles the high-density guard for SA. For degree-six SOS the rich and six-point inequalities in the original physical encoding require only scalar multipliers. The cubic guard with arbitrary linear-square multipliers follows from the high-index moment inequality E[(∑Yᵢ)³g²]≥(bq−√(bq))³E[g²] and the identity for cardinality. Taking c_D sufficiently small gives uniform strictly positive slack in the affine bounds for all d. Behrend's lower bound makes all excluded O(t²) high translates negligible. Since the proof uses pseudoexpectations, it yields no actual four-free counterexample.

The standalone check exhausts all 29 cyclic patterns, verifies 34,200 distinct coded sites and tests 8,697 displacement/start pairs. [Run the check](h2-local/check_coding.py)

An additive-energy estimate increases the allowable width by a factor growing with the crossing index, and a star of progression constraints gives an upper bound for this particular moment rule. [Sparse links and their limitations](h2-local/SparseLinkAtoms.md)
