# Improving the five-term area and the polynomial factor

For all sufficiently large integers j,
$$
r_5(2^j)\ge c\,2^j j^{-1}\,2^{-A j^{1/3}},\qquad
A=3\big(2\log_2(3/2)\log_2(1/P)\big)^{1/3}<4.997016,\quad
P=\frac{1998175143623}{30884355840000}.
$$
Here P is the exact area of a planar construction. Two changes independently improve the previous lower bound. The choice of angular intervals increases the area, and all shell tests can be combined into one scalar statistic with a controlled fourth difference. [Underlying construction](AsymmetricTerminalBlock.md) · [Rational area calculation](check_terminal_refinement.py) · [Independent proof audit](QuarticHeightAudit.md)

## Use the best two intervals at each height

Keep all heights and both radius profiles of the verified 24-segment construction. Its height checks require only that the displacement in either upper angular branch be strictly between −L and L. They apply with two branches at every upper height, since the height certificate tests both congruences everywhere. Put w=2L. At each height take the intervals attaining H(w) in the exact angular capacity theorem, translated by −w/2. Use the single interval when w exceeds 5/23. All these intervals stay within the required displacement range and retain the same torus character t↦4t. Their endpoints are piecewise affine and Lipschitz on each of finitely many open regions. At a branch birth or a break in a chosen chart we can trim a height strip of radius 1/m. This costs O(1/m) in planar area. The trim on angular ends absorbs the variation of every Lipschitz endpoint as before. Every linear or quadratic input whose five samples stay close enough in height therefore has the required local angle sign and preserves its degree once its angular fourth difference vanishes. [Exact angular capacities and charts](FixedProjectionAngularOptimum.md) · [Height hypotheses and verifier](check_bent_terminal.py)

Using e=3/52, the resulting area is
$$
P=\frac1{16}+e\left(-\frac1{12}-2\int_0^4g(v)\,dv+
                   \int_{-1/3}^1H(2L(u))\,du\right).
$$
Integrate on the original grid subdivided at the crossings of 1/16, 1/5 and 5/23 by 2L. The integral is rational and gives the value above, approximately 0.0646986180956721. Some of the formerly single-arc heights now support a second arc. The improvement is about 0.00001201 in area. [Profile data](bent24.json) · [All 32 angular branch cases](check_general_angular_upper.py)

## A fourth-difference estimate for height motion

Write a real quadratic height trajectory as p(t)=u+v(t−2)+b(t−2)² for 0≤t≤4. Its observed heights at the five integer times lie in [0,4/13]. Quadratic interpolation from the three nodes 0,2,4 has Lebesgue function bounded by 5/4 on this interval, so |p(t)|≤5/13<1 throughout. For instance on [0,2] only the Lagrange coefficient t(t−2)/8 can be negative and it is at least −1/8. Reflection handles [2,4].

Take f(x)=x²+λx⁴ with λ=1/100. Write a=p(t), z=p'(t), h=p''(t). The chain rule gives
$$
(f\circ p)^{(4)}=24\lambda z^4+144\lambda a z^2h+
                 (6+36\lambda a^2)h^2\ \ge\ 12\lambda z^4+h^2.
$$
Indeed the magnitude of the mixed term is at most 12λ z⁴+432λ a²h² by completing a square, and 6−396λ a²≥1. Integrating the fourth derivative over the sum of four independent uniform variables on [0,1] gives the forward fourth difference at zero, by the fundamental theorem of calculus applied four times. Jensen and the symmetry of those variables give
$$
\Delta^4(f\circ p)(0)\ \ge\ 12\lambda |p'(2)|^4+|p''|^2
                  =12\lambda |v|^4+4b^2.
$$
This controls both terms coordinate by coordinate with constants independent of the number of coordinates.

For m coordinate pairs put the single auxiliary statistic Σ f(s) in a bin of width γm⁻⁴, after Σs has forced all heights to be real quadratics. The fourth difference of this sum is at most 8γm⁻⁴. Since the displayed lower bounds are nonnegative, every coordinate has |v|≤Cγ^(1/4)/m and |b|≤Cγ^(1/2)/m². A sufficiently small fixed γ makes all five heights differ by less than the trim margin divided by the relevant endpoint Lipschitz constants. This replaces the earlier bin of width γm⁻⁵ for Σs².

## A single shell for all four statistics

Take the same trims of size 1/m. For one retained coordinate pair put G(s)=Cs+f(s), where the fixed positive constant C exceeds 1+16 sup|f| on [0,4/13]. Let Y=(s,y) and define
$$
 F_m(s,t)=K_m G(s)-L_0 y+\|Y\|^2,\qquad K_m=K_0m^4.
$$
Here L₀,K₀ are sufficiently large positive absolute constants, chosen in this order. The value y is the angular lift designated by the chart containing (s,t). All such lifts have bounded magnitude independent of m. We describe a deterministic test for any five retained samples in a single coordinate pair on a quadratic torus progression.

* The integer fourth difference of the height is nonnegative. If it is positive, then Δ⁴G≥1 by the choice of C. Otherwise both third differences vanish, and the displayed quartic-height inequality gives Δ⁴G≥12λ|v|⁴+4b². Thus Δ⁴G≥0 in every case.
* There is a constant c₁>0, uniform over samples and large m, such that Δ⁴G<c₁m⁻⁴ guarantees that all five heights belong to the same trimmed chart and that all five retained angular values, relative to their designated centers, lie in the untrimmed intervals at one common height. Indeed the quartic-height inequality controls the maximum height change by a constant times (Δ⁴G)^(1/4) when Δ⁴G≤1. There are finitely many height interfaces, each trimmed by 1/m, and the angular endpoints have uniformly bounded Lipschitz constants on their regions. In this case Δ⁴y is a nonpositive integer. If it vanishes, both components of Y are ordinary real quadratics.
* If Δ⁴G≥c₁m⁻⁴, choose K₀ so large that K_m Δ⁴G≥2(|L₀Δ⁴y|+|Δ⁴‖Y‖²|+1). This is possible by boundedness of y and Y. Then Δ⁴F_m≥1. In the other case, if Δ⁴y≤−1 choose L₀>1+16 sup‖Y‖² to give Δ⁴F_m≥1. The only remaining case has real quadratic Y and Δ⁴y=0. In that case
$$
 \Delta^4 F_m=K_m\Delta^4G+\Delta^4\|Y\|^2
              \ \ge\ \Delta^4\|Y\|^2=6\|\Delta^2Y\|^2\ge0 .
$$

Under the product measure of m trimmed coordinate pairs, the scalar sum ΣF_m has standard deviation O(m⁴√m), because the pairs are independent. With positive constant probability it lies in an interval of length O(m⁴√m). Put this sum in **one** bin of width δ=c m √K_m M^(−1/m), chosen by averaging. In the optimizing regime 8δ<1. If all five images of an integer polynomial are retained, then the fourth difference of the sum is at most 8δ. Every single-coordinate fourth difference is nonnegative, so no coordinate can have a difference ≥1. All Y are ordinary real quadratics. For degree-two input, use also Δ⁴G≥4b²=(Δ²s)². The sum is bounded below by K_m Σ(Δ²s)²+6Σ‖Δ²Y‖², and above by 8δ.

For a degree-one input all these real trajectories are affine. Indeed the heights have integer second difference of magnitude <1. The actual angular representatives on a single physical arc of width ≤1/4 are affine. In a two-arc chart the character 4t and the relation 4Δ²y=y₀+y₄−2y₂ give Δ²y=0 since its second difference is an integer and its span is at most one. The folded single-arc representations multiply the affine physical representatives by four and subtract a fixed constant. Hence both Cs and y are affine now, f″≥2, and in every coordinate Δ²F_m≥2K_m(Δs)²+2‖ΔY‖². The same bin bounds the total second difference by 2δ. This deals with repeated values of a quadratic input as in the original construction.

For either actual input degree t, the vector of highest differences belongs to a 2m-dimensional ellipsoid with the m height coordinates weighted by K_m and angular coordinates of weight one. Scaling the m height axes by √K_m and using the unit ball volume gives the projected torus measure at most (Cδ/(m√K_m))^m. The Jacobian factor is K_m^(−m/2). For each of at most 4M nonzero integer highest differences the projected slope has the Haar law, under the fixed character (s,t)↦(s,4t). With the stated δ and a sufficiently small constant c, a union bound leaves a slope avoiding all such ellipsoids. Averaging a common origin then gives a set of integers avoiding all nonconstant linear and quadratic five-term inputs.

The single bin retains a fraction at least a constant times δ/(K_m√m), namely √m/√K_m times M^(−1/m). Because K_m=K₀m⁴, the true relative inner density is at least c P^m m^(−3/2) M^(−1/m). The outer factor d^(−3/2) and inner factor m^(−3/2) multiply, with d and m both of order j^(1/3). Together they give j^(−1). The original two nested optimizations give the leading coefficient stated above. [Ball and shell transfer](TerminalDerivation.md) · [Outer interval construction](FiveTermInterval.md)
