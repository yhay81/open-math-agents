# Sharp local fractional 3-AP cuts on seven and eight integer points

For a nonempty finite set of integers S, let H(S) have one vertex per point and one edge per nonconstant three-term arithmetic progression. Its fractional chromatic number is the minimum total mass of nonnegative weights on independent sets that cover each vertex to mass at least one. Set κ₃(t) = min 1/χ_f(H(S)) over 1 ≤ |S| ≤ t.

**Theorem.** κ₃(7) = κ₃(8) = 1/2. Write B = {0,2,3,4,5,6,8}. On seven points equality holds exactly for translates and dilates of B. On eight points equality holds exactly for sets containing a translate and dilate of B or forming an eight-term progression. The classification uses the complete finite calculation below.

## A short proof of both constants

Graham's parameter W*(3) is the minimum cardinality of an integer set forcing a monochromatic three-term progression in every two-coloring. The known theorem W*(3) = 9 gives an independent-set partition into two parts for every set of at most eight points. This gives χ_f ≤ 2 for each such set. The known value is stated in Graham's problem in the AIM workshop proceedings and in Croot–Lev. Tressler gives a computer-assisted proof, together with the stronger example of a four-term-progression-free forcing set of size nine. The classical interval van der Waerden number alone only gives the forcing example. [AIM, problem 1.9](https://aimath.org/WWN/additivecomb/additivecomb.pdf) · [Croot–Lev, §3.6](https://math.haifa.ac.il/seva/Papers/Montpr.pdf) · [Tressler, 2010, §2.1.2, Propositions 6 and 9](https://escholarship.org/uc/item/7kc6d61j)

Give 4 weight two in B, every other point weight one. Any independent subset has weight at most four. To see this, subtract 4 so the six peripheral points are ±1, ±2, ±4. Without the center those six decompose into the two disjoint progressions (−4,−1,2) and (−2,1,4). With the center, at most one point of each magnitude can be used. Selecting three magnitudes forces the signs at adjacent magnitudes to alternate, since (0,a,2a) is forbidden. Either alternating triple is one of the two forbidden peripheral progressions. Thus each independent set weighs at most four out of eight. Summing the covering constraints with these vertex weights yields χ_f ≥ 2. A matching partition of the untranslated B is {0,2,5,6} and {3,4,8}.

For the other eight-point extremizer, every five-point subset of {0,…,7} contains a three-term progression, as can be verified over 56 subsets. Uniform unit weights therefore attain eight divided by four. An explicit independent partition is {1,2,5,6} and {0,3,4,7}.

## Complete incidence census

Order the vertices increasingly. An incidence mask records which triples are progressions, with bits indexed by triples in lexicographic order and the least significant bit first. Maximality is by edge inclusion on the same ordered labels. All 9,257 feasible masks at seven vertices and all 203,218 at eight have a proper two-coloring. They have 2,238 and 46,299 maximal masks, respectively. Counts of each exact fractional chromatic number follow.

| χ_f | Seven, all | Seven, maximal | Eight, all | Eight, maximal |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 1 | 0 |
| 3/2 | 5,985 | 496 | 107,663 | 6,699 |
| 8/5 | 370 | 158 | 22,563 | 6,327 |
| 13/8 | 0 | 0 | 998 | 998 |
| 5/3 | 2,401 | 1,296 | 58,243 | 25,695 |
| 17/10 | 0 | 0 | 28 | 28 |
| 12/7 | 0 | 0 | 2 | 2 |
| 7/4 | 490 | 278 | 13,264 | 6,174 |
| 16/9 | 0 | 0 | 2 | 2 |
| 9/5 | 4 | 4 | 215 | 183 |
| 11/6 | 5 | 5 | 192 | 152 |
| 24/13 | 0 | 0 | 2 | 2 |
| 13/7 | 0 | 0 | 4 | 4 |
| 15/8 | 0 | 0 | 8 | 8 |
| 19/10 | 0 | 0 | 2 | 2 |
| 2 | 1 | 1 | 31 | 23 |

Exactly one seven-point mask attains 2. Its relations force B up to dilation and translation. Indeed the central point bisects each opposite pair. The three positive offsets are a, 2a, 4a by the relations containing the center and two successive positive offsets. Among the 31 extremal eight-point masks, 30 contain this seven-point mask exactly once, and 22 of these 30 are maximal. The remaining mask is the full eight-term progression. The checker tests these equivalences on every feasible mask.

## Why the enumeration is complete

Write g_i = x_(i+1) − x_i > 0. Each triple i < j < k has the integer linear form f = ∑_(i ≤ h < j) g_h − ∑_(j ≤ h < k) g_h. Its edge is present exactly when f = 0. At a node, imposed equations define K = {g ≥ 0 : Fg = 0}. We retain its primitive extreme rays and require K to meet the strictly positive orthant.

A form which vanishes on every ray is forced. A remaining form can vanish at a strictly positive point precisely when it takes both signs on the rays. For necessity, a strictly positive zero of a nonnegative form on K would admit a small subtraction of any chosen ray while staying in K, forcing the form to vanish on that ray. For sufficiency, add a small positive multiple of a strictly positive point in K to each of two opposite-sign rays, then interpolate to zero. The forced mask itself is realizable by positive integer gaps. For instance, take a positive integer combination of all its rays with coefficients 1,z,z²,… in a positive integer variable z. Every form outside the forced mask is a nonzero polynomial in z and has finitely many roots. The same argument covers arbitrary real input sets.

When cutting by an equation f = 0, retain the rays on its wall. For each pair of rays x,y with f(x)>0>f(y), add the primitive vector along f(x)y − f(y)x. These generators suffice because any conic combination on the wall has equal positive and negative f-mass. Pair these masses to write that combination as a conic sum of the stated wall vectors and the original zero rays. A nonnegative vector in a linear kernel generates an extreme ray exactly when its support is inclusion-minimal among nonzero feasible supports. Indeed if a strictly smaller support occurs, subtract a small multiple of its vector. Conversely, two nonproportional vectors of the same minimal support can be subtracted up to the first vanishing coordinate, contradicting minimality. Thus redundant generators can be discarded using support inclusion.

Start with the coordinate axes. Branch on every opposite-sign form, closing each new node under forced equations. Equal forced masks define equal cones, so duplicates can be skipped. Induction on the added equations covers all feasible masks. For a maximal mask a positive sum of rays realizes it, and the full checker verifies its integer gaps explicitly. For every mask the checker tests an actual complementary pair of independent sets and certifies χ_f by producing both a fractional coloring and dual weights with the same objective. It checks the resulting cover and every independent-set weight by integer arithmetic.

## Replays

The standalone Python 3.10+ replay checks the two-color theorem and seven-point extremal weights without a solver, data files, or compiler.

```sh
python3 verify_eight_local.py
```

It chooses a two-coloring valid on the forced edges and branches only on remaining equations that could make a monochromatic triple. All realizations on which that coloring fails occur in one of these branches. It visits 56 cones for seven vertices (23 uniform-color leaves) and 759 for eight vertices (339 such leaves). It also checks the nine-point forcing interval over all 256 colorings modulo color swap.

The complete enumeration and the equality characterization use two small C++17 programs. Run without defining NDEBUG so their certificate assertions remain enabled.

```sh
c++ -std=c++17 -O2 local_ap_flats.cpp -o local_ap_flats
c++ -std=c++17 -O2 local_fractional.cpp -o local_fractional
for t in 7 8; do
  ./local_ap_flats "$t" "local-max-$t.txt" "local-all-$t.txt"
  ./local_fractional "$t" "local-all-$t.txt" --masks
  ./local_fractional "$t" "local-max-$t.txt"
done
```

The all-mask file contains one decimal mask per line. The maximal-mask file also supplies a strictly positive integral gap vector. Both programs run single-threaded. Classification of this finite family alone provides no asymptotic upper bound for r₃(N).

## Exact optimum on dyadic intervals

Let U(N,t) be the maximum of the sum of all coordinates when every valid linear cut on at most t indices is imposed. For dyadic N≥8, U(N,8)=N/2. The constant vector 1/2 works on every eight-point configuration by taking a proper coloring and randomly exchanging its colors. The reverse bound follows by partitioning into consecutive blocks of length eight, each with at most four selected points.

For dyadic N≥64, U(N,7)=N/2 too. Use the same constant vector. For the upper bound take the weight-two-center cut above on dilates of B inside {0,…,63}. A nonnegative integer combination of 64 such cuts gives each of the 64 coordinates total weight 255956. Since every original cut has right side half its total weight, the sum of the coordinates is at most 32. Tiling by 64-point blocks proves the claim. The verifier multiplies out the short certificate using integers. [Integer cover](tiling7-64.json) · [Cover verifier](verify_seven_cover.py)
