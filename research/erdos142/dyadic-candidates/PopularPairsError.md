# Uniform pair counts with an explicit error term

For k=3,4 and all large N, every conclusion of the [popular-pair theorem](PopularPairs.md) has the stronger simultaneous lower bound
$$
          cN\left(r_k(N)/N\right)^2 \exp(-C\sqrt{\log\log N}).
$$
This applies to all shifts of the pair statistic, and when k=4 to the disjoint six-point statistic on one set of at least half the extremal cardinality. The upper bound remains CN(rₖ(N)/N)². For the ordinary pair statistic it applies to every fixed k≥3. In the latter case one can replace the square-root power in the error by 1/⌈log₂ k⌉. All constants may depend on k. This gives explicit bounds in terms of the actual extremal density; an independent asymptotic formula for rₖ is open.

## A fiber with many popular shifts

Write X=N, α=rₖ(X)/X. Choose the large prime p used for the fiber in the companion note, and another prime p/100<q<p/50. At large scales the prime number theorem ensures these choices. Let S maximize rₖ(⌊q/4⌋), with cardinal s. The interval partition argument again gives s≥c pα and S is cyclically k-term-free in the prime group of order q. Fix U=S and choose a uniformly random invertible affine image V of S in this group. For each h modulo q let Yₕ=|(U+h)∩V|. Its mean is μ=s²/q. Its variance is at most μ: every point has inclusion probability s/q, and two distinct points both belong to V with probability s(s−1)/(q(q−1)) by double transitivity. The resulting pair covariance is nonpositive. By Chebyshev the expected number of shifts with Yₕ<μ/2 is at most 4q/μ. Behrend and p=X^(1−o(1)) ensure μ→∞. Thus some choice of V has at least q/2 shifts with Yₕ≥μ/2.

Lift both U and V to two full periods on [0,2q−1], and translate the second lift by 4q. Their union S′ has size 4s. Each double lift is k-term-free, since its underlying group is cyclically k-term-free and three points of a common residue cannot fit. An integer progression meeting both pieces has step greater than the diameter of either piece; thus it cannot contain three points. The union lies in [0,6q−1], of width less than p/2. It is therefore also cyclically k-term-free in Z/p, by uniqueness of signed consecutive differences in this small interval. For each good h∈[0,q−1], every source in U counted by Yₕ lifts from the first period into the second piece at difference 4q+h. We have built a set S′ in Z/p with |S′|≥c pα, and a fixed positive fraction of all nonzero shifts have at least c|S′|²/p pairs. The statement about a positive fraction holds uniformly as X grows.

## Simultaneous shifts

From the first pass of the [digit construction](PopularPairs.md), choose a cyclic three-free alphabet T in Z/H, where H is within fixed positive factors of (log X)² and every label difference has at least ρ≥H exp(−C√log H) representations. Such moduli exist at every scale by the prime choice in that argument. In particular ρ/log X→∞. As before choose p so M=Hp lies between X/(2K) and X/K and put independent affine images of the new S′ in the T-fibers.

For a shift (e,v) with e≠0 take a matching of at least ρ/3 label pairs. The count on each matched pair has mean |S′|²/p, variance at most that mean by the same two-point calculation conditional on one affine image, and exceeds half the mean with probability at least 1/2 for all large X. For e=0 and v≠0 take the |T| independent fibers. The random dilation tests a uniform nonzero difference of S′. By the popular-shift property just proved, each fiber has at least c|S′|²/p pairs with a fixed positive probability. The successes in either case are independent. Chernoff now gives failure probability at most exp(−cρ) for reaching cρ|S′|²/p pairs at a fixed shift; a union bound deals with all M≤X shifts. Shift zero trivially has the same lower bound. Since ρ/H≥exp(−C√loglog X), this proves the displayed estimate. The interval lifts and six-site templates are unchanged.

For the k-dependent refinement, first run this second construction at scale Z with the **fixed** base-37 alphabet and enough levels to have 2ᵗ≥C log Z; it needs no previously constructed large alphabet at that stage. The modulus H₀=37ᵗ is polynomial in log Z. The result is a cyclic k-term-free set at modulus b comparable to Z, with minimum pair multiplicity at least cb αₖ(Z)²/(log Z)^C. The classical Rankin-type lower bound αₖ(Z)≥exp(−Cₖ(log Z)^(1/⌈log₂ k⌉)) absorbs the logarithmic loss. Use this cyclic k-term-free alphabet for T at Z=(log X)². It has minimum multiplicity ρ≥H exp(−Cₖ(loglog X)^(1/⌈log₂ k⌉))≫log X, giving the asserted sharper error. This last alphabet only needs to be k-term-free and need not be three-term-free. The initial alphabet and the two-lane fiber argument still work for any k≥3. [O’Bryant, Proposition 1](https://arxiv.org/abs/0811.3057)

For offsets outside the multiples of a fixed prime, two independent affine copies suffice to attain a constant times Nα² in the six-site statistic, with no logarithmic factor. [Construction and residue range](OffMultiples.md)


## A weaker numerical input suffices for the crossing comparison

Suppose the upper estimate H2 of [reduction 43300](https://github.com/lefttosolve2/open-math-agents/pull/43300) is available. At a first three-term density crossing put y=r₃(n)/n. For each η>0 the unconditional cyclic construction gives a short-shift lower bound cη n α₄(n)^(2+η)/(log n)^η, using the more elementary first construction. The sparse rich-triple case is already covered by averaging in the reduction, so H2 supplies an upper bound D n y^(1+δ) at a single tested shift. Even the weaker known three-term estimate y≤C/(log n)² gives (log n)^η≤C^(η/2)y^(−η/2). Combining the two inequalities yields

    α₄(n) ≤ Cη′ y^((1+δ−η/2)/(2+η)).

The exponent is greater than one half for 0<η<δ. Thus the separate four-term polylogarithmic estimate used in the standalone H1 proof is unnecessary for the conditional implication **H2 implies the parent crossing comparison**. The three-term input has already been formalized in this event's repository. [Existing three-term input](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H1.lean) · [Finite cyclic construction](CyclicFiberStep.md)
