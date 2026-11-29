# A density-sensitive Gowers-norm obstruction

Let I=[0,N)⊂ℤ/p with 4N<p<8N and p>k, let A⊂I avoid proper ordinary k-progressions, and write β=|A|/N. Use normalized Haar expectations on ℤ/p and put u=‖1_A−β1_I‖_{U^{k−1}}. For fixed k≥3 and β^{k−1}N sufficiently large in terms of k,

    u ≳ₖ β^{(k+1)/2}.

In particular for k=4 one obtains u≳β^{5/2}. This applies to each of the near-extremal sets with exact triple counts, including the examples with a small linear Fourier coefficient at every frequency. The result follows by keeping the discarded square averages in the standard Cauchy–Schwarz proof of the generalized von Neumann inequality. [Generalized von Neumann argument, Green and Tao, Section 5](https://people.maths.ox.ac.uk/tillmann/GreenTao.pdf#page=11)

Here are the details. For distinct slopes λ₀,…,λ_{k−1} in the prime field, write Λ for the normalized multilinear configuration average of functions evaluated at x+λ_i d. Choose one distinguished function f and any ordering g₀,…,g_{k−2} of the rest. One has

    |Λ| ≤ ‖f‖_{U^{k−1}} · ‖g₀‖₂ · ∏_{j=1}^{k−2} ‖ |gⱼ|² ‖_{U^j}^{1/2}.

At step j, shift the x variable to make the pivot form independent of d. The existing difference directions at the pivot are (λ_pivot−λ_previous)h_i for independent uniform h_i, so they are still independently uniform. Cauchy–Schwarz in x and all previous h_i, followed by duplicating d as d+h_{j+1}, removes the pivot. Its squared average is E|g₀|² at the first step. At step j≥1 it is the product of |gⱼ|² over one additive j-cube, averaged over its base point and the previous directions, hence precisely ‖ |gⱼ|² ‖_{U^j}^{2^j}. After the 2^{−(j+1)} power, this gives the stated factor. The final full cube of f contributes its U^{k−1} norm. All slope differences used are nonzero in the prime field; this derivation applies after any reorder of the pivots. For j=1 the norm is the absolute value of the mean.

Apply the bound to the telescoping difference between Λ(1_A,…,1_A) and Λ(β1_I,…,β1_I) with standard slopes 0,…,k−1. The distinguished factor is 1_A−β1_I. Assume u≤β, as otherwise the desired conclusion already holds. For each j≥1, if gⱼ=1_A then |gⱼ|²=1_A, whose U^j norm is at most u+β by monotonicity and the triangle inequality. If gⱼ=β1_I then this norm for |gⱼ|² is at most β². Either possible g₀ has ‖g₀‖₂≤√β. The absolute difference is therefore at most k (2β)^{(k−1)/2} u.

On the other side, each cyclic progression wholly in I has identical ordinary differences: two consecutive differences have absolute value <N and their difference is divisible by p. Only constant progressions contribute for 1_A, giving exactly |A|/p². For 1_I the count is at least cₖ>0, witnessed by base point x<N/2 and step 1≤d≤(N−1)/(2k). Hence the absolute difference is at least cₖβ^k−|A|/p², which is ≥cₖβ^k/2 under the indicated hypothesis. Combining these estimates proves the claim. For β=N^{−o(1)} the diagonal correction condition is automatic.
