# Major arcs of actual extremizers on typical dyadic scales

Let N=2^j, let m=N/2^w be an integer, and suppose the dyadic deficit
increase Dₖ(j)−Dₖ(j−w) is at most η≤1. For any maximizing k-free
A⊂[1,N] write μ for the uniform probability on A and ν for the uniform
probability on [1,N]. For each positive integer d cut each of the d
residue classes into successive runs of m sites followed by a shorter
tail, omitting empty runs. The total variation distance between the
two laws on this partition is at most

    e^η − 1 + e^η d·2^(−w).

Indeed any full cell C has μ(C)≤rₖ(m)/rₖ(N)≤e^η ν(C).
The positive part of μ−ν on all full cells therefore sums to at most
e^η−1. The at most d remaining cells each have μ-mass at most
e^η m/N. Summing positive differences is exactly total variation.
For a set of size (1−δ)rₖ(N) replace e^η by e^η/(1−δ).

Within any cell the oscillation of exp(2πi(a/d+β)n), with integer a
and real β, is at most 2π|β|dm. Approximating by one value on each
cell yields, simultaneously for all a,d,β,

    |μ̂(a/d+β) − ν̂(a/d+β)| ≪ η + d(1+N|β|) 2^(−w).

This controls the centered coefficient, including frequencies within
1/N of zero where ν̂ can be large. Purely periodic bounded tests
enjoy the same total-variation estimate without a phase approximation.

The exceptional-window lemma in TypicalDyadicGrowth gives η→0 on
density-one exponents for any w(j)=o(j^(1−1/⌈log₂k⌉)). For example,
w=⌊j^(1−1/⌈log₂k⌉)/log j⌋ controls all major arcs with
d(1+N|β|)≤2^(w/2) simultaneously, for all maximizers. The moduli
grow exponentially in the dyadic window width, although the
relative-count conclusions for individual tiny cells do not extend
to this range.
[Dyadic exceptional sets and unaligned progressions](TypicalDyadicGrowth.md)

For k=3,4, let s=D₃(j) on a sequence realizing any chosen limit of
D₄(j)/D₃(j). Given width w(s)=o(s), take a block of T=⌊s²/H(s)⌋
successive exponents, choosing H(s)→∞ slowly enough that w=o(√T).
The ratio changes by only O(√T/s)=o(1). The exceptional proportions
for both k tend to zero after choosing η→0 with w/√T=o(η). A
common index in the block thus inherits the same limit and both
major-arc conclusions. For the relative-count conclusion in
TypicalDyadicGrowth one can likewise demand q(s)=o(s/log s) by
choosing H slowly enough that q log T=o(√T). Raghavan's Theorem 1.4,
in the form s≫(j/log j)^(1/6), therefore permits every prescribed
q(j)=o(j^(1/6)/(log j)^(7/6)) for the original L≥N/q counts. The
selected exponent is j+O(s²/H)=j+o(j), since s=O(√j); asymptotic
envelopes in j can be taken uniformly over this block.
[Raghavan, version 3, Theorem 1.4](https://arxiv.org/html/2603.27045v3)

This transfer preserves accumulation values. Returning to literal
first-crossing hypotheses requires a positive exponent margin, or
another argument controlling multiplicative endpoint constants.
