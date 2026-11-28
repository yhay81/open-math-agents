# A two-interval construction for four-term progression-free sets

For all sufficiently large integers j, the true four-term extremal number satisfies

    r₄(2ʲ) ≥ c · 2ʲ j^(1/4) 2^(−A√j),     A=2√(2 log₂(9/5))=2.60460654465115…

Consequently a dyadic candidate 2ʲ jᵇ 2^(−a√j) with any fixed a>A cannot give the true order for any b. At a=A it requires b≥1/4. This improves the coefficient 2√log₂(24/7)=2.666539… obtained by using the known three-term construction as a four-term construction. The upper estimate needed to determine the true order for four terms is open. [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290) · [Hunter on the longer-progression approach, §5.2](https://arxiv.org/html/2401.16106v2#S5.SS2)

## An interval calculation on the circle

Take B=(0,2/9)∪(4/9,7/9) in the unit circle, of measure β=5/9. On the second interval put e(x)=1 and on the first put e(x)=0. Define

    f(x)=(2x−e(x))²−5e(x).

For any circle progression x₀,x₁,x₂,x₃ in B with step θ, its ordinary energy difference satisfies

    f(x₀)+f(x₃)−f(x₁)−f(x₂) ≥ 4 ||2θ||²,                    (1)

where ||·|| denotes distance to the nearest integer. Reversal lets us take 0<θ<1/2. The case θ=0 is immediate, and at θ=1/2 the two values alternate so both sides vanish.

Write xᵢ=a+iθ−wᵢ with 0≤xᵢ<1, w₀=0. Only five combinations of interval labels and integer wraps occur. The entire list follows by intersecting four pairs of linear inequalities. More explicitly, if the ith label interval has endpoints ℓᵢ,uᵢ, the possible a lies strictly between maxᵢ(ℓᵢ+wᵢ−iθ) and minᵢ(uᵢ+wᵢ−iθ). Comparing each lower endpoint to each upper endpoint gives the following table.

| Labels | Wraps | Possible θ | Energy difference |
|---|---|---|---|
| 0000 | 0000 | (0,2/27) | 16θ² |
| 1111 | 0000 | (0,1/9) | 16θ² |
| 0101 | 0011 | (11/27,1/2) | 4(2θ−1)² |
| 1010 | 0112 | (11/27,1/2) | 4(2θ−1)² |
| 0110 | 0001 | (7/27,1/3) | 16θ²−12θ+12 |

The last polynomial is 16(θ−3/8)²+39/4, which is greater than 4||2θ||². The four other rows give (1) directly. Two independent exact-rational methods check all possible labels and wraps. [Polygon clipping](check_four_arc_cells.py) · [Elimination of a](check_four_arc_independent.py) · [Lean 4.33.1 verification of the classification and curvature inequality](FourArc.lean)

## A shell of useful thickness

In dimension d write F(x)=Σᵢ f(xᵢ) on Bᵈ. Under uniform measure conditioned on Bᵈ the coordinates are independent and f is bounded by an absolute constant. Hence an interval of width C√d contains the F-values of at least half the measure βᵈ. For any 0<Δ≤√d, one interval of width at most Δ contains a set S of measure at least c βᵈ Δ/√d. This follows by subdividing the first interval and applying the pigeonhole principle.

Choose Θ uniformly on the d-dimensional torus. For each 1≤h≤N, the vector 2hΘ is uniform. The probability that its vector of centered representatives has Euclidean norm at most R is at most (C₀R/√d)ᵈ. For example, integrate exp(−d||x||₂²/(2R²)) on Euclidean space and multiply by exp(d/2) to obtain the bound with C₀=√(2πe). Choose R=√d N^(−1/d)/(2C₀). A union bound over h excludes at most 2⁻ᵈ of all Θ. Fix one of the remaining Θ.

Use Δ=R², which is at most √d in the optimized range. A four-term progression in any orbit n↦x+nΘ inside S would have summed energy difference at most 2Δ. Inequality (1) makes that difference at least 4||2hΘ||₂²>4R² for its positive step h≤N. Thus its preimage in [1,N] is four-term-free for every translation x. Averaging the translation gives at least N·measure(S) selected integers. We have proved

    r₄(N) ≥ c N (5/9)ᵈ √d N^(−2/d).

Set N=2ʲ and choose the nearest integer to √(2j/log₂(9/5)). The exponent d log₂(9/5)+2j/d is A√j+O(1), and √d is comparable to j^(1/4). This gives the displayed bound without prime distribution assumptions. The shell argument is in the spirit of [Green and Wolf](https://arxiv.org/abs/0810.0732) and [Elkin](https://arxiv.org/abs/0801.4310).

## Independent discrete check on the leading coefficient

There is also a prime-coordinate argument. Choose d distinct odd primes pᵢ between Q and 2Q, with Q=⌈N^(1/d)⌉; there are enough such primes for the chosen d by the prime number theorem. In coordinate i, lift the residues a with a/pᵢ∈B and assign the integer height pᵢ² f(a/pᵢ). Every nonconstant four-term progression modulo pᵢ has strictly positive height difference by (1). The product of the primes is at least N, so a positive step h<N cannot vanish in all coordinates. Apply independent random translations to n modulo the primes and take one common sum of integer heights on these residues. The mask measure product is at least c βᵈ since d/Q→0. The conditional sum of the heights has standard deviation O(√d Q²), so averaging gives at least c Nβᵈ/(√d Q²) at one level. This recovers the same exponential coefficient with the smaller prefactor j^(−1/4).

[Independent thin-shell transfer by counting and removing bad progressions](FourArcThinShell.md)

The volume 5/9 is rigorously optimal over arbitrary energies and unions of up to three arcs for this common curvature criterion. [Matching method upper bound](FourArcOptimality.md)
