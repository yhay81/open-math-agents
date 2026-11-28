# Uniform cyclic popular differences without an upper bound for rₖ

For every fixed k≥3 and every ε>0, at every sufficiently large N there is a cyclic k-free set in a cyclic group of order M comparable to N which has at least cε M (rₖ(N)/N)^(2+ε) ordered pairs at **every** shift. One can prescribe a fixed constant interval for M/N as in the earlier prime-scale construction. This proof only needs a Behrend-type lower bound on the interval density and a supply of k-free digit alphabets with near-full difference exponent. The latter supply was constructed directly from Behrend and the finite affine procedure. [Kernel-checked arbitrarily efficient four-free alphabet](GoodAlphabet.lean) In particular no quantitative upper bound for r₄ is needed to close the mathematical H1 of [reduction 43300](https://github.com/lefttosolve2/open-math-agents/pull/43300). [Two-stage finite Lean proof](CyclicFiberPowers.lean) · [Prime fiber lift](PrimeFiber.lean)

## Deterministic self-correlations for every field shift at once

Let S⊂Fₚ have s elements. For any L≤p with Ls≥2p, take any I⊂Fₚ of size L. For each ordered pair i,j∈I use the set (j−i)⁻¹S as a fiber, declaring zero-slope fibers empty. Here inverse denotes inverse image of multiplication. At any v∈Fₚ the total number of self-pairs with displacement v across these L² fibers is at least L²s²/(2p).

Indeed r_S(h)=#{x∈S:x+h∈S}. With H(x)=Σᵢ1_S(x+i v), translation invariance and Cauchy–Schwarz give

    Σᵢⱼ r_S((j−i)v) = Σₓ H(x)² ≥ (Ls)²/p.

The L diagonal terms each equal s. Removing them costs Ls≤(Ls)²/(2p). For j≠i multiplication by j−i is a bijection and identifies the summand with the desired fiber count. This works simultaneously for every v, including v=0. [Kernel-checked deterministic self-shift inequality](DeterministicSelf.lean)

## Separate low-residue labels

Put α=rₖ(N)/N. Fix η=ε/2. Choose a positive integer base b and a cyclic k-free digit set with at least ρ≥2 representations of every difference such that log b/log ρ≤1+η. Arbitrarily good three-free alphabets already suffice for every k≥3 by the first construction; for k=4 one may instead use the stronger mod-17 digit. Take L=⌈64/α⌉ and take t minimal with ρᵗ≥8L². Then 8L²≤ρᵗ≤8ρL² and the labels T modulo H=bᵗ have at least ρᵗ pairs for each shift. We have H≤(8ρL²)^(1+η). By Behrend, α≥N⁻ᵒ⁽¹⁾ and therefore H=Nᵒ⁽¹⁾. Choose a prime p comparable with N/H so that Hp is in the requested constant interval; p>H and p≥L for all sufficiently large N. A cyclic k-free S⊂Fₚ of size s≥pα/16 is available from a short interval extremizer. Thus Ls≥2p. In the proof for k=4 these prime choices and the density comparison have already been kernel-checked.

Reserve L² distinct labels in T in any order. Fill them by the deterministic fibers above. Fill every other label by a separate, independent uniformly random invertible affine image of S. Every progression in this assembly has zero low-residue step, then zero field step because it lies in one k-free fiber. The Chinese remainder theorem identifies the group with Z/(Hp). All shifts with zero low-residue component already have the required mass from the reserved fibers alone.

## Nonzero low-residue shifts

Fix a shift (e,v) with e≠0. Removing the reserved labels destroys at most 2L² of the original ≥ρᵗ directed e-pairs. The remainder contains a matching of at least (ρᵗ−2L²)/3 directed pairs: a selected edge conflicts with at most two other edges in this graph of paths and cycles, also allowing the reversed edge in a two-cycle. The matching has at least 2L² edges, so choose two groups of L² vertex-disjoint edges each.

On an edge the number Y of v-pairs is the intersection of one uniformly random affine image with a fixed translate of another, independent one. Conditionally on the first image it has mean μ=s²/p and variance ≤μ, by double transitivity (distinct inclusion indicators have nonpositive covariance). Hence P(Y<μ/2)≤4/μ. For either group the probability that at least half its edges are bad is at most 8/μ by Markov, and the two groups are independent. Except with probability ≤64/μ², one group gives at least L²μ/4 pairs. There are fewer than Hp shifts. Their total failure probability is at most 64Hp³/s⁴≤C H/(pα⁴)=N^(−1+o(1)), which is less than one at large N. All shifts therefore simultaneously have at least L²s²/(4p) pairs for a single assignment.

Finally L²/H≥cη α^(2η) and s/p≥α/16, giving the claimed order Mα^(2+ε). The finite geometric packing then yields the literal six-site H1 for k=4, including small n as in the earlier bridge. [Kernel-checked interval packing](Palette29Bridge.md)

The complete k=4 construction and transfer are verified in one Lean file against the exact H1 declaration. [Proof and audit details](official-h1/README.md)

The ordinary-pair upper bound for the interval problem is C Nα² by averaging all short differences. The new argument proves the matching limiting exponent two simultaneously for every fixed k≥3, without invoking the 2026 general upper-bound manuscript. The exponent refers to the pair count as a function of the actual extremal density.
