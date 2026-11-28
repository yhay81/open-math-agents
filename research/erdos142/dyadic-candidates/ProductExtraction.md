# Localized positive result for properly encoded products

Let \(C_1,\ldots,C_m\) be finite nonempty sets of integers. Write \(P=\prod C_i\) with coordinatewise midpoint relations. Allow a nonconstant product triple to be constant in some coordinates. Let \(V_i(x_i)\) be the optimal midpoint-walk lifetime in \(C_i\) as defined in [CurvatureTrap](CurvatureTrap.md), and \(H_i=\max_{C_i}V_i\). Then the exact product formula is
\[
                        V_P(x)=\sum_{i=1}^{m}V_i(x_i).
\]
Indeed, at least one coordinate acts nontrivially in any proper product progression. The Bellman inequalities thus show that the sum on the right is a nonnegative supersolution for the product, proving the upper bound. For the reverse inequality, run a near-optimal finite-horizon policy on one coordinate with all others held fixed, then do so successively on the other coordinates. Let each finite horizon tend to infinity. Common random signs in moves with several active coordinates cannot improve the total optimum.

Suppose a one-dimensional encoding of \(P\) is injective and takes every midpoint equality among its images back to a coordinatewise midpoint equality. On **every** subset \(A\) of that image, every bin \([h,h+1)\) for \(V_P\) contains a three-progression-free subset of \(A\), namely all its points in the bin. Indeed the center's value exceeds the average endpoint values by at least one. In particular
\[
 \alpha_3(A)\ \ge\ \frac{|A|}{1+\sum_i H_i}.
\]
There is a stronger estimate for subsets of relative product density \(\beta=|A|/|P|>0\):
\[
 \alpha_3(A)\ \ge\
       \frac{c\,|A|}{1+\sqrt{\log(4/\beta)\sum_i H_i^2}}
\]
with an absolute constant. Under the uniform law of \(P\), the summands \(V_i\) are independent and have ranges of lengths \(H_i\). Hoeffding's inequality puts all but a fraction \(\beta/2\) of the product in an interval of length at most \(\sqrt{2\log(4/\beta)\sum_i H_i^2}\). This interval retains at least half of \(A\), and at most two plus its length unit bins suffice. The case in which all \(H_i=0\) is immediate. The estimate also holds if \(P\) itself admits many four-term progressions.

For example the digit alphabet \(C=\{0,1,2,4\}\) in radix 9 has proper midpoint pairs only at 1 and 2. Its exact lifetime vector at \(0,1,2,4\) is \((0,3/2,1,0)\). There are no midpoint carries in this radix since every pair of digits has sum in \([0,8]\). The product \(C^m\) encoded in \([0,9^m-1]\) is four-progression-free, since any such progression must be constant in every coordinate. Consequently every subset \(A\) of density \(\beta\) in this product contains a three-progression-free subset of size \(\gg |A|/(1+\sqrt{m\log(4/\beta)})\). On the full product the denominator is \(O(\sqrt m)\) even though its optimal uniform-curvature range is exactly \(3m/2\). For arbitrary subsets the weaker \(O(m)\) bound and \(|A|/9^m\le(4/9)^m\) imply \(\alpha_3(A)\gg |A|/[1+\log(9^m/|A|)]\). This is a restricted internal extraction theorem. It imposes a carry-free coordinate structure that the near-extremal counterexamples in the companion note do not assume.
