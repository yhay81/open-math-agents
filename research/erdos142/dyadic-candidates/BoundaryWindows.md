# A finite five-term upper bound from integer window occupancies

The single tabulated premise r₅(115)≤67 implies
$$
                 r_5(2^{30})≤619{,}501{,}910 .
$$
The earlier arithmetic-window bound was 619,752,148 at the same length. The improvement counts the boundary sites separately on each slope and uses the fact that each occupancy is an integer. The argument is at one finite scale. [Previous estimates and definitions](WindowTransition.md) · [Numerical premise](https://oeis.org/A003004/b003004.txt)

## Integer inequality

Write S=|A| for a k-term-free integer subset of [1,N]. Take m≥2, D≥m, N≥(m−1)D and a nonnegative integer a. Let r be an upper bound on rₖ(m), use local upper bounds Rᵥ≥rₖ(v), and write
$$
 c=1-(m-1)/D,\qquad h=\max(1/(k-1),(D+1-R_{D+1})/D),\qquad
 J=m(r-c)-(r-1)h .
$$
Let Qₗ(z)=Σᵤ1_A(z+ℓu) for u=0,…,D and ℓ=1,…,m−1. Expanding the squared occupancy of an m-window of random step u−v on the integers gives mS+2Σₗ(m−ℓ)Σ_z Qₗ(z)²/(D+1)². Remove the u=v contribution m²S/(D+1), then condition on u≠v. The transitions between consecutive m-windows on each line give an average deficit of at least (r−1)hS, by the run-count and difference-average estimates (3) in the earlier note. Consequently
$$
        \sum_{\ell=1}^{m-1}(m-\ell)\sum_z Q_\ell(z)^2
               ≤ D(D+1)JS/2 .
$$

There are N+ℓD possible starts with a nonempty sampling window. The geometric number of sites inside [1,N] is v at exactly 2ℓ starts for every v=1,…,D, and equals D+1 at N−ℓD starts. This follows by moving each window endpoint across the interval one integer at a time. Each contributing set of indices is consecutive, hence Qₗ(z)≤Rᵥ. For an integer 0≤x≤R put P(R)=max(0,a−R)max(0,a+1−R). Then
$$
           x^2≥(2a+1)x-a(a+1)+P(R).
$$
Indeed the difference without P is (x−a)(x−a−1), nonnegative at every integer and increasing as x descends below a. Sum this lower bound using Σ_z Qₗ=(D+1)S. Write A₀=m(m−1)/2, B₀=m(m−1)(m+1)/6. With positive denominator the result is
$$
 S≤\frac{a(a+1)(A_0N+B_0D)-2B_0\sum_{v=1}^D P(R_v)
                     -(A_0N-B_0D)P(R_{D+1})}
 {(2a+1)(D+1)A_0-D(D+1)J/2}.
$$
No global padding is used in this estimate.

## Numerical certificate

Take N=2³⁰, k=5, m=115, D=7704, a=4445 and r=67. Splitting consecutive blocks of 115 and using monotonicity gives Rᵥ=67⌊v/115⌋+min(v mod 115,67). The fraction in the displayed upper bound is exactly 201607363197043392/325434611. Rounding down proves the claim. The standard-library Python program checks the integer inequality, verifies the boundary multiplicities, exhaustively tests several small parameter choices, and replays the rational certificate. [Exact checker](WindowCaps.py)
