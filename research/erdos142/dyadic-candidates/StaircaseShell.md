# A piecewise-constant height profile and a cubic cost for crossing a boundary

For all sufficiently large integers j the five-term extremal function satisfies
$$
r_5(2^j)\ge c\,2^j j^{-5/6}\,2^{-A j^{1/3}},\qquad
 A=3\big(2\log_2(3/2)\log_2(1/P)\big)^{1/3}
 =4.99103429570775\ldots ,
$$
where the area is the exact rational
$$P=7543016708901581/115447600000000000.$$
The preceding [overlapping-height construction](shifted-terminal-seam.md) gave the prefactor j⁻¹. Here the angular intervals stay fixed between finitely many height boundaries. Crossing a boundary can then be detected by a cubic hinge, which is cheaper than controlling all height motion by a quartic. This is a lower bound on the true fixed-length problem.

## Verifying the constant intervals

Keep e=37/500, height cut c=−11/100 and the same two upper centers. On the lower range round g **down** to a multiple of 10⁻⁶. On the upper range round L **up** to a multiple of 10⁻⁶. At this rounded L use the exact two-arc capacity charts H(2L), with the single-arc case where prescribed. The area is calculated by integrating each horizontal step against the original rational height variable. Endpoints of the finitely many bands may be discarded. L stays below 1/8. [Rational rounding and integration](check_staircase_height.py) · [Independent antiderivative calculation](check_staircase_area_independent.py)

For the regular negative-height patterns in the earlier verifier, the two separating inequalities have residuals at most −30/(24·100000) and −54/(24·100000). Rounding alters these quantities by at most 8·10⁻⁶ and 6·10⁻⁶, respectively. In the exceptional boxes enlarge every original angle interval on both sides by 10⁻⁵. The ten signed linear projection tests still exclude every lattice point in every angle word after 1,024 boxes. Each rounded physical interval is inside this enlargement. The endpoints of a live secondary interval are piecewise affine with slopes bounded in magnitude by 5/3 as functions of L. Increasing L to the threshold can drop this branch. The lower radius and the upper primary endpoints move by at most 10⁻⁶. Thus the new profile still forbids a negative fourth height difference. [Original regular vertex test](check_bent_terminal.py) · [Exceptional test](check_shifted_terminal.py)

## A scalar energy detecting chart changes

Let D be the finite set of internal boundaries of the new height bands. Put
$$
 f(s)=s^2+\lambda s^4+\sum_{u\in D}\gamma_u(s-u)_+^3,
 \qquad \lambda=10^{-3},\quad
 \gamma_u>0,\quad \sum_u\gamma_u\le10^{-3}.
$$
The number of boundaries can be large. It is fixed independently of m,j. Let G(s)=Cs+f(s) with a sufficiently large fixed C, so a positive integral fourth height difference gives Δ⁴G≥1. If that height difference vanishes, both third differences vanish, because their sum is an integer of magnitude less than 1 and the height interval has width less than 1/3. The five heights are then samples of a real quadratic p on [0,4]. Its interpolation from 0,2,4 has |p(t)|≤5/12, as in the [preceding shell estimate](QuarticHeightShell.md).

Write z=p′ and h=p″. On the open smooth pieces of f the fourth derivative of f∘p is
$$
 24\lambda z^4 +6 f'''(p)z^2h+3 f''(p)h^2.
$$
There f″≥2 and |f‴|≤24λ+6Σγᵤ≤0.03. Young's inequality bounds the absolute cross term by 12λ z⁴+3(0.03)²h²/(4λ). Thus the smooth part dominates 12λ z⁴+h². At a transverse crossing p(c)=u its fourth derivative additionally has the positive atom 6γᵤ|z(c)|³ at c. This follows from the jump in the third derivative, and holds for both crossing directions. A tangency contributes no jump.

For four unit forward differences the integrating kernel is the density B₄ of the sum of four independent uniform [0,1] variables. It satisfies B₄(c)≥min(1,c,4−c)³/6 on [0,4]. On [0,1] it is c³/6, on [1,2] it is (c³−4(c−1)³)/6 and is increasing, and it is symmetric about 2. Integrating the derivative measure yields Δ⁴G≥h² on every real quadratic height input.

Trim the heights within distance t=1/m of every boundary, at a total area loss O(1/m). No angular-end trimming is required, since a single band has constant intervals. If the five retained heights are in more than one band, some boundary separates two samples. If |h|≥t^(3/2), its square already costs t³. Otherwise the range is at least 2t, hence max|z|≥t/2 by the mean-value theorem. Since the change of z is at most 4t^(3/2), for all large m the derivative has one sign and its maximum magnitude is at most twice its minimum. At the unique crossing c with this boundary, both endpoint heights are at distance at least t from it. It follows that
$$
 |z(c)|\min(c,4-c)\ge t/2,\qquad |z(c)|\ge t/4 .
$$
The positive atom therefore contributes at least a fixed multiple of t³, uniformly over all the finitely many possible boundaries. In summary, either all samples lie in one band or Δ⁴G≥c₀m⁻³. The smooth part of the estimate still supplies (Δ²s)² for real quadratic inputs. Also f″≥2 for the later affine-input argument.

## Shell and volume

For each of m independent planar coordinates put Y=(s,y), with the same angular lift y as in the fixed charts, and use the scalar
$$ F_m=K_mG(s)-L_0 y+\|Y\|^2,\quad K_m=K_0m^3.$$
First choose L₀ larger than the bound for the fourth difference of the squared norm, then K₀ large enough to dominate both bounded angular terms whenever a band crossing occurs. This forces the fourth difference of each coordinate energy to be at least one in the inconsistent cases. In one band the angular sign and its equality case follow from the [exact chart theorem](FixedProjectionAngularOptimum.md). When both heights and angular lifts are ordinary real quadratics the fourth difference is at least Kₘ(Δ²s)²+6‖Δ²Y‖², and the affine second-difference estimate is at least 2Kₘ(Δs)²+2‖ΔY‖². These lower bounds give precisely the weighted ellipsoids in the earlier quartic-height proof.

A shell of width δ=c m√Kₘ M^(−1/m) retains, by concentration and binning, a fraction at least c′√m M^(−1/m)/√Kₘ of the product of the trimmed areas. The excluded ellipsoids in 2m torus coordinates have volume at most (Cδ/(m√Kₘ))^m, so the same choice of c handles all nonzero leading integer differences by a union bound. The fixed finite number of trims gives (P−O(1/m))^m≥c″P^m. Thus the inner density is at least c″′P^m m⁻¹ M^(−1/m). The outer shell supplies d^(−3/2); both m and d are of order j^(1/3). Their product gives the displayed j^(−5/6). [Full earlier shell and ellipsoid proof](QuarticHeightShell.md) · [Outer optimization](FiveTermInterval.md)

The exponents are unchanged if one keeps the previous area 4916247029788543/75244500000000000 as a rounded-down lower estimate. At the new stated area the cubic crossing argument is needed for the improved polynomial factor.
