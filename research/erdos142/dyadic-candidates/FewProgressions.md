# The sharp density scale when some progressions are allowed

For k≥3 and integers 1≤L≤N, let Tₖ(A) count ordinary k-term progressions in A⊆[N] with positive common difference, each once. Define Hₖ(N,L) as the largest density |A|/N subject to Tₖ(A)≤N|A|/L. Write ρₖ(L)=rₖ(L)/L. Uniformly in both parameters,
$$
  \tfrac12\rho_k(L)\le H_k(N,L)
    \le \frac{4}{1-1/(2(k-1))}\rho_k(L).
$$
The lower bound already holds when each point starts at most N/L progressions. In particular −log Hₖ(N,2ʲ)=log(2ʲ/rₖ(2ʲ))+O(1) throughout N≥2ʲ. This gives a finite alternative comparison on a larger interval with an additive constant on the logarithmic deficit scale. The comparison is useful even when L is much smaller than N.

## Lower construction

Take a largest k-free subset B of [L], and repeat its residue pattern modulo 2L. The best translate restricted to [N] has at least N|B|/(2L) sites by averaging. In a progression in the periodic set, use the representatives in B after undoing the translation. All consecutive second differences are divisible by 2L and have absolute value at most 2(L−1), so they vanish. A nonconstant progression in B is impossible in either orientation. Consequently the original common difference is a multiple of 2L. The number per starting point is at most ⌊(N−1)/(2L(k−1))⌋.

## Upper estimate by affine sampling

Choose a prime 2N<P≤4N and uniformly random u∈F_P and v∈F_P^×. Restrict u+vi, 1≤i≤M≤N, to its preimage of A. Removing the starts of all surviving progressions leaves a k-free subset of [M]. Each site occurs with probability |A|/P. For a fixed index progression, the starting image and nonzero step are uniform among P(P−1) ordered possibilities. A progression in A considered modulo P lifts to an ordinary one in either orientation by the second-difference bound. Thus precisely 2Tₖ(A) image pairs succeed. With Jₖ(M)=∑_{d≥1} max(M−(k−1)d,0)≤M²/(2(k−1)), this proves
$$
 |A|/P\le \rho_k(M)+\frac{2J_k(M)T_k(A)}{M P(P-1)}.
$$
Take M=L and move the second term to the left using the count budget and P−1≥2N. The sample estimate is a Varnavides-type averaging argument. The single-window deletion and the Kelley–Meka bound appear in the merged work of @mijuny using the earlier Lean proof submitted by @adammcarter in #3227, which credits Kelley and Meka, plby/lean-proofs, LeanAPAP and AddCombi. [Event proof #49001](https://github.com/lefttosolve2/open-math-agents/pull/49001) · [Original formalization #3227](https://github.com/lefttosolve2/open-math-agents/pull/3227)

## Three-term estimates at a dyadic length

The formalized theorem Erdos3KM.pg gives D₃(j)=log(2ʲ/r₃(2ʲ))≥c′j^(1/12) eventually. In particular the relative error in the k=3 sparse-layer comparison is O(D₃(j)^(−1/2))=O(j^(−1/24)). Raghavan's paper gives the stronger D₃(j)≥c(j/log j)^(1/6), and hence O((log j/j)^(1/12)) there. [Sparse layer comparison](SparseLayerProfile.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem4)

For the absolute budget T₃(A)≤N^(2−δ), with fixed 0<δ≤1, take N=2ʲ and M=2^⌊δj/2⌋. The affine estimate gives |A|/N≤4ρ₃(M)+N^(−δ/2)/4. This transfers the formalized exponent 1/12, or the stronger published-preprint exponent (j/log j)^(1/6), to all such sets, including those avoiding any fixed longer progression. Sets with N^(2−o(1)) triples remain relevant on the dense side.

A second elementary estimate works on [N] itself. Independently retain points with probability q and delete starts of remaining triples. Then r₃(N)≥q|A|−q³T₃(A). For |A|≥3r₃(N)/2 take q=3r₃(N)/(2|A|) to obtain T₃(A)≥4|A|³/(27r₃(N)²). Thus a bound T₃(A)≤jᴮ|A| for any fixed B costs only a polynomial factor in the bound on |A|. Related event work already uses hypergraph alteration and affine-window supersaturation. The broader density envelope above requires both the sampling and the periodic construction. [Earlier cyclic supersaturation reduction](https://github.com/lefttosolve2/open-math-agents/blob/bd284d8e33348df8ca9a25a6d8d79057c5e57e0b/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.lean)

The finite verification checks 983,050 affine inequalities and 455 density envelopes, including the displayed periodic witnesses. [Standalone Python verification](check_few_progressions.py)

There are also matching estimates in arbitrary finite integer sets of unbounded diameter. They give the worst possible three- or longer-progression-free fraction at bounded mean degree and the largest fractional chromatic number at bounded maximum degree. [Proof](RelativeProgressionDegree.md)

Triple counts differing from the interval benchmark give an explicit discount on the density at a shorter dyadic length. In the four-free case Fox–Pohoata also bounds the branch rich relative to the square of the cardinality. [Proofs and prior work](TripleCountDiscount.md)
