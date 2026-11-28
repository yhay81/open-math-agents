# A density-threshold test for explicit dyadic profiles

For fixed k≥3, write R(j)=rₖ(2ʲ) and D(j)=log₂(2ʲ/R(j)). A dyadic candidate g(j)=2ʲ·2⁻ᴾ⁽ʲ⁾ has the right order precisely when D(j)=P(j)+O(1). Splitting an interval into equal halves gives R(j+1)≤2R(j), so D is nondecreasing. Szemerédi's theorem implies D(j) tends to infinity. Define the first crossing entirely in integer terms by

    Tₖ(m) = min {j ≥ 0 : 2ᵐ rₖ(2ʲ) ≤ 2ʲ}.

If Tₖ(m)>j, there is a k-AP-free subset of [2ʲ] of density strictly greater than 2⁻ᵐ. At or after the crossing every k-AP-free subset of that dyadic interval has density at most 2⁻ᵐ.

The coefficient 6 below comes from the classical construction. Our [explicit outer-layer improvement](FiveTermInterval.md) excludes coefficient 6 as a matching profile. The inverse calculation remains useful for testing smaller coefficients.

## An unconditional two-term obstruction for five terms

For k=5, O'Bryant's lower bound gives D(j)≤6j^(1/3)−(1/6)log₂j+O(1). Inverting it yields a one-sided inequality for all sufficiently large integer m, with an absolute constant C,

    T₅(m) ≥ m³/216 + (m² log₂ m)/144 − C m².

In particular, the liminf of (T₅(m)−m³/216)/(m² log₂ m) is at least 1/144. The log correction follows from the polynomial factor in the construction. [O'Bryant, Theorem 1 with D=1](https://arxiv.org/pdf/0811.3057)

There is also a converse test. The following are equivalent.

1. r₅(2ʲ) is within constant factors of 2ʲ j^(1/6)·2^(−6j^(1/3)).
2. T₅(m)=m³/216+(m² log₂m)/144+O(m²).

The improved interval construction rules out both assertions at coefficient 6. More precisely, set A=6(log₂(3/2))^(1/3). Its lower bound corresponds to b=−1/3 in the inverse formula below. For all large m it yields

    T₅(m) ≥ A⁻³(m³−3m² log₂m) − C m².

This raises the leading coefficient from 1/216 to 1/(216 log₂(3/2)). At A, any proposed polynomial prefactor jᵇ must have b≥−1/3. The two-term expansion with an O(m²) error would be necessary and sufficient for a matching estimate at b=−1/3. [Improved interval construction](FiveTermInterval.md) · [Known upper bounds for the threshold](FiveTermUpper.md)

For the [stronger terminal block](AsymmetricTerminalBlock.md) the leading coefficient becomes A*=3(2 log₂(3/2) log₂(6240/(506−3√1238)))^(1/3), with b=−5/2. In particular

    T₅(m) ≥ (A*)⁻³(m³−(45/2)m² log₂m) − C m².

This stronger leading coefficient eventually dominates the previous two threshold bounds. At A*, a matching polynomial factor must have b≥−5/2.

## Proof of the inverse formula

Fix h≥2, A>0 and b real, and set P(j)=A j^(1/h)−b log₂ j. This function is eventually increasing. For m large, let sₘ=(m+hb log₂m)/A. Substitution gives

    P(sₘʰ) = m + hb log₂A − hb log₂(1+hb log₂m/m) = m+O(1).

Replacing m by m+c with fixed real c shifts this last expression by c+o(1). The first integer index where P reaches an integer level m therefore lies between s_(m−C)ʰ and s_(m+C)ʰ up to integer rounding for some constant C. Expanding the h-th power, each bound equals

    A⁻ʰ mʰ + h² b A⁻ʰ m^(h−1) log₂m + O(m^(h−1)).

Conversely, replacing m by m+C in the displayed two-term expression shifts its leading value by h C A⁻ʰ m^(h−1)+o(m^(h−1)). A sufficiently large fixed C absorbs either implied crossing error. Thus a nondecreasing unbounded D satisfies D=P+O(1) if and only if its level crossings obey that two-term expansion. One-sided inequalities invert with their direction reversed. The integer version of the comparison of crossings, including both implications, is in FirstPassage.lean.

For the result above, h=3, A=6 and b=1/6. Hence A⁻ʰ=1/216 and h²b A⁻ʰ=1/144. Controlling only the leading term T₅(m)∼m³/216 would leave a potentially unbounded multiplicative error in the original cardinality.

## Published bounds after substituting N=2ʲ

Rankin introduced the higher-length construction in 1961. O'Bryant's 2008 preprint, revised in 2010 and published in 2011, gives the following explicit refinement. Put h=⌈log₂k⌉ and Aₕ=h·2^((h−1)/2). For k fixed and sufficiently large j,

    rₖ(2ʲ) ≥ cₖ 2ʲ j^(1/(2h)) · 2^(−Aₕ j^(1/h)).

In particular h=2 for k=4 and h=3 for 5≤k≤8. [Rankin, Proceedings of the Royal Society of Edinburgh A 65](https://doi.org/10.1017/S0080454100017726) · [O'Bryant, Electronic Journal of Combinatorics 18, P59](https://arxiv.org/abs/0811.3057)

For k=4, the Elsholtz–Hunter–Proske–Sauermann construction for three terms also applies because any four-term progression contains three consecutive terms. Their June 2024 Theorem 1.1 gives D₄(j)≤(2√log₂(24/7)+o(1))√j. The coefficient is strictly smaller than 2√2. Consequently the explicit O'Bryant lower bound at k=4 cannot itself be a Θ answer, even with its j^(1/4) factor. The result does not settle the sharp coefficient. [EHPS, Theorem 1.1](https://arxiv.org/html/2406.12290v1#S1.Thmtheorem1)

Green and Tao's 2017 four-term bound gives r₄(2ʲ)≪2ʲ j^(−c). Leng, Sah and Sawhney's five-term paper appeared as a December 2023 preprint and in Mathematical Proceedings of the Cambridge Philosophical Society in 2024. Their general k≥5 preprint appeared in February 2024. Both use a saving exponential in a power of log log N, or equivalently rₖ(2ʲ)≪ₖ2ʲ exp(−c′ₖ(log j)^cₖ) for some 0<cₖ<1. [Green–Tao](https://arxiv.org/abs/1705.01703) · [LSS, five terms](https://arxiv.org/abs/2312.10776) · [LSS, Theorem 1.1 for k≥5](https://arxiv.org/html/2402.17995v2#S1.Thmtheorem1)

The September 23, 2026 OpenAI manuscript gives rₖ(2ʲ)≤Cₖ2ʲ exp(−c′ₖ j^εₖ) for each fixed k≥3. The main theorem takes εₖ>0 and does not optimize it. The accompanying Lean statement concerns the divergent reciprocal-sum corollary. [Primary theorem and exact quantifiers](https://raw.githubusercontent.com/openai/math/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex) · [Formalization scope](https://raw.githubusercontent.com/openai/math/main/lean/docs/159.md)

Thus the family 2ʲ jᵇ 2^(−A j^α) with A>0 is excluded for α<εₖ and α>1/h. If εₖ<α<1/h, these particular upper and lower bounds leave all A>0 and b open. At α=1/h the O'Bryant comparison excludes A>Aₕ, and also excludes A=Aₕ with b<1/(2h). For k=4 the EHPS comparison already excludes all A>2√log₂(24/7) at α=1/2. A matching exponent by itself would still leave the coefficient and potentially unbounded lower-order corrections undetermined.

## A consequence across progression lengths

For each fixed k≥3, choose K>k so large that 1/⌈log₂K⌉<εₖ. Comparing the O'Bryant lower bound for K against the 2026 upper bound for k gives, for some c>0,

    rₖ(2ʲ)/r_K(2ʲ) ≤ exp(−c j^εₖ)

eventually. Iteration gives an infinite strictly increasing chain of growth orders. There must also be infinitely many adjacent pairs k,k+1 for which r_(k+1)(2ʲ)/rₖ(2ʲ) is unbounded. Otherwise a finite product of bounded adjacent ratios would contradict a separated pair beyond the last exception. This extends the earlier k=3 versus large K observation in TomsBack's event note 137875. The proof identifies neither a numerical K for the 2026 theorem nor any particular adjacent pair such as 4 and 5.

Morris, Ortega and Rué's July 2026 paper proves a separate counting reduction for every n and k≥3 (Theorem 1.4), with the sharper 1+o(1) statement in the exponent for infinitely many n when k≥5 (Theorem 1.3). The count gives an equivalent extremal problem and no closed growth profile. [Morris–Ortega–Rué](https://arxiv.org/html/2607.17746v1#S1.SS1)
