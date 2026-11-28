# Independent check of the weighted single shell

The latest terminal area is P=1998175143623/30884355840000. In the optimizing regime the weighted shell gives

    R₅,₂(M)/M ≳ P^m m^(−3/2) M^(−1/m).

Used in the outer interval construction, this proves

    r₅(2^j) ≳ 2^j j^(−1) 2^(−A j^(1/3)),
    A=3(2 log₂(3/2) log₂(1/P))^(1/3)=4.9970159897474….

## Geometry and moving endpoints

After centering the displacement envelope of width w=2L at zero, the two upper angular intervals have displacement endpoints −w/2, p−w/2 and d−w/2, d+q−w/2, respectively. They stay inside (−L,L) pointwise. Both physical centers c₀=1/8 and c₁=3/8 remain fixed, including on the third capacity segment where d depends on height. Thus y=4(t−c_τ) has the common projected angle 4t modulo the same half-integer shift on either upper branch. In the lower chart y=4t. Positive differences have the same torus projection throughout each chart.

The full-height proof of Δ⁴s≥0 tests both inequalities on all height triples, including the part of the upper band which formerly admitted one branch only. The calculation in check_bent_terminal.py has no conditional on the old cutoff in its vertex loop. Its common-branch estimate uses only |t−c_τ|<L and its mixed-branch estimate uses the sum of these bounds. The new intervals satisfy these hypotheses. The area can be integrated independently with a truncated-power representation of H: its slopes are 2, 2/3, 1/24 and 1, with jumps at 1/16, 1/5, 5/23. The accompanying check_height_shell_area.py gives the lower and upper areas as 2194799/41600000 and 1843645752577/154421779200000.

Within each of the finitely many height regions every endpoint is Lipschitz in physical height. Remove height strips of radius 1/m at all region boundaries, including branch births, and physical angular strips of width 1/m at each endpoint. Narrow arcs may disappear and still cost at most 2/m each. The retained planar area is at least P−C/m, so its m-fold power is at least a fixed multiple of P^m. If five sample heights have diameter well below 1/m, they belong to a common height region. If the diameter times the largest endpoint Lipschitz constant is below 1/m, each surviving displacement belongs to its own branch's untrimmed interval at the first sample's height. The branch labels can vary among the samples.

## Difference estimates

The height lies in (0,4/13), so the sum of its two integer third differences has magnitude <12/13. If the fourth difference vanishes, both third differences are zero. For p(t)=u+v(t−2)+b(t−2)² interpolating the real heights, three-point Lagrange interpolation on 0,2,4 gives |p(t)|≤5/13. For f(x)=x²+x⁴/100, Young's inequality in the fourth derivative gives

    (f∘p)⁽⁴⁾ ≥ (12/100)(p′)⁴+(p″)².

Integration against the sum of four independent uniform variables and Jensen give Δ⁴(f∘p)≥(12/100)|v|⁴+4b². In particular it bounds (Δ²s)² as well as the first-order motion. A small coordinate bound c/m⁴ therefore implies diameter O(c^(1/4)/m). The large coefficient of s in G=Cs+f separates positive integer Δ⁴s from the small coherent case. The large coefficient K_m=K₀m⁴ in F_m=K_m G−L₀y+||(s,y)||² separates motions of size at least c/m⁴, including incoherent configurations at chart boundaries. Choose L₀ before K₀, using uniform bounds on all raw representatives.

The angular sign then gives a gap of at least one whenever its fourth difference is negative. For equality the five real coordinates are quadratic. In a two-branch chart and for an originally affine input, the constant second difference k of the ordinary y-values is integer. Common width w≤1/4 implies |4k|=|y₀−2y₂+y₄|<2, so k=0. On a single physical arc of width ≤1/4 the representatives already have zero second difference for affine input. The same argument applies to the heights by their width. These conclusions also apply to repeated sample values of integer degree-two inputs.

On the coherent quadratic samples the identities give

    Δ⁴F_m ≥ K_m (Δ²s)² + 6||Δ²(s,y)||².

For affine samples Δ²f(s)≥2(Δs)² since f″≥2 everywhere, and hence

    Δ²F_m ≥ 2K_m (Δs)² + 2||Δ(s,y)||².

All coordinate fourth differences before enforcing coherence are nonnegative. In a shell of width δ with 8δ<1 the whole fourth difference has magnitude at most 8δ. This excludes every incoherent coordinate. Only for affine inputs do we subsequently use the second differences, whose sum has magnitude at most 2δ.

## Ellipsoid volume, shell and optimization

Let t be the true degree 1 or 2 and q=Δᵗh(0) for the integer input h. Then 1≤|q|≤2M. For an input surviving the shell, the lifted highest-difference vector lies in

    K_m ||ΔᵗS||² + ||ΔᵗY_ang||² ≤8δ.

Its torus class is q times the full-dimensional Haar slope after the map (s,t)↦(s,4t) in each pair. For one q the probability is bounded by the Euclidean volume of the displayed ellipsoid: projection on the torus cannot increase measure, even if representatives wrap. Its volume is π^m(8δ)^m/(m! K_m^(m/2)), at most (8π e δ/(m√K_m))^m. With δ=c m√K_m M^(−1/m), the union bound over at most 4M signed q is ≤4(8π e c)^m<1 for a sufficiently small absolute c and large m. For m comparable to √log M this δ tends to zero exponentially in m, making 8δ<1 legitimate.

The retained-coordinate statistics have absolute value O(K_m). Product independence and Chebyshev put a fixed positive fraction of the product mass into an interval of length O(K_m√m) for their sum. Some bin of width δ has mass ≳P^m δ/(K_m√m), which is the displayed inner density because √m/√K_m is a constant times m^(−3/2). Average the common origin only after choosing a slope that avoids the ellipsoids: it gives M times the shell's Haar mass without further loss.

Write α=log₂(1/P), β=log₂(3/2). The three exponential costs are βd+αm+2j/(dm). At the real minimizer each term equals (2αβj)^(1/3), and rounding d,m to nearby integers incurs O(1). The outer M=⌈C√d·2^(2j/d)⌉ changes (log₂M)/m by O((log d)/m)=o(1) relative to replacing log₂M by 2j/d. Since both dimensions are comparable to j^(1/3), the outer d^(−3/2) times the inner m^(−3/2) gives j^(−1). This is an analytic estimate for the genuine extremal function.
