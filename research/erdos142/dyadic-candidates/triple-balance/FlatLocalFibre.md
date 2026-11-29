# Prescribing local pattern counts in the Fourier-flat construction

Fix a finite family 𝒫 of distinct translation classes of k-free patterns on the integers, each normalized to minimum zero and containing at least two sites. Put d=max_{P₀∈𝒫} max P₀. This supplement adds independent floor/ceiling choices for every local inclusion count to the simultaneous exact global triple count and continuous Fourier bound. It uses the parameters and common rich/poor templates of the [Fourier-flat construction](FourierFlat.md). In this supplement P denotes its fibre length, Q its lower modulus, and N=PQ for dyadic N; a pattern in the family is written P₀.

## Lower labels with a margin

In the random construction Q=mL, independently pick one site uniformly in each class modulo m, so each possible site is retained with probability 1/L. Choose L comparable to C_d m/η with the constant sufficiently large. Remove one participating site for each below-mentioned configuration. We require that for r₁,r₂,r₃ in the final label set B,

    dist(r₁−2r₂+r₃, Qℤ) ≤ 2d   implies   r₁=r₂=r₃.             (1)

For three distinct labels and any fixed error in [−2d,2d] there are at most Q² ordered possibilities, each with probability at most L⁻³. This includes tuples sharing a residue mod m: their joint probability is zero. For tuples with precisely two distinct labels, the linear form reduces to ±(r−s) or ±2(r−s). Each prescribed error gives O(Q) ordered pairs since multiplication by two has kernel of size at most two in the cyclic group. The inclusion probability is at most L⁻². The expected number of violations is O_d(Q²/L³+Q/L²)=O_d(m²/L). Markov gives at most ηm deletions with fixed high probability. The Fourier-flatness test for the initial labels has failure probability o(1), hence a common choice exists. The deletions change all unnormalized exponential sums by at most ηm and the reference constant changes by at most another ηm. In particular the continuous label estimate remains valid. Write n=|B|=(1−O(η))m.

Property (1) also implies that any two distinct labels have circular distance greater than 2d, by applying it to (r,r,s). Choose three distinct labels for special uses. The local label r_* can be taken with 0≤r_*≤Q−1−d since at most d labels are excluded by this inequality.

## A single fibre supplies every prescribed local count

Fix the common template size b supported by the main and global-filling constructions. Declare the final size in advance to be a=(n−1)b and set β=a/N. For each P₀ ask independently for either integer bracketing

    H_{P₀}(a)=(N−max P₀)(a)_{|P₀|}/(N)_{|P₀|}.

Here a=N^(1−o(1)), β→0 and mβ→0. For the last statement it suffices that b≤rₖ(N), giving mβ≤m² exp(−log(N/rₖ(N)))=o(1) with the stated choice of m. For every fixed pattern, Nβ^{|P₀|}→∞.

In the special lower label r_* allow sites Qv+r_*+u, with u∈[0,d]. Choose a k-free upper label set E⊂[0,P) of extremal size, hence |E|≥b. Assign different v∈E to individual cells, each reserved for one fixed pattern P₀. Their translates have no endpoint wrap since r_*+d<Q. For each P₀ reserve ceil H_{P₀}(a) labels (even when the alternative floor is selected). The total number of labels and the total number of selected sites g are both O_𝒫(1+Nβ²)=o(b), because Nβ²=aβ=(n−1)bβ. Thus there are enough upper labels.

The sites of different cells of this fibre are at distance at least Q−d>d, so a translate of a pattern of diameter at most d cannot use two cells. Inserting a whole P₀ cell supplies exactly one translate of P₀, none of a different normalized pattern of the same size, and O_𝒫(1) of any shorter tested pattern. Assign the desired counts in descending order of cardinality. For a pattern of size h, the already assigned larger cells yield O_𝒫(1+Nβ^{h+1})=o(H_{P₀}(a)) occurrences. Insert the target number minus this already supplied number. The subtraction is nonnegative for large N and never exceeds the reserve. Let G denote the resulting set in the special fibre, and g its actual cardinality.

Every site in the entire construction is attached to a unique seed r∈B and has lower residue r+u with u=0 except at r=r_*, where 0≤u≤d. For any ordinary triple the second difference of the lower seeds is congruent modulo Q to the negative second difference of three u's. Its circular distance is therefore at most 2d. Equation (1) forces all three seeds equal. Successive triples force all seeds of a k-progression equal as well. Inside r_*, an ordinary progression has upper labels in an ordinary progression because Q>2d forces the actual second differences of the u coordinates to vanish first. If the upper progression is nonconstant it contradicts the k-free label set E; otherwise it lies in one individual cell, where its pattern is k-free. This reasoning applies to the union of **all reserved cells**, not just the ones chosen for a particular rounding. Within G different upper cells may create unrestricted triples; their total number, including the within-cell ones, is bounded by g². Since H_N(a) is asymptotic to a³/(4N), g²/H_N(a)=O_𝒫(β)=o(1).

A translate of any tested pattern cannot cross between lower seeds: two of its sites would have circular lower-seed separation at most 2d (their actual displacement and their offset difference each have magnitude ≤d). In an ordinary lower seed all distinct sites differ by at least Q>d. Consequently the global tested pattern counts are exactly those in G.

## Exact size, centered counts, and Fourier control

Use n−3 ordinary lower fibres of size b each, as in the Fourier-flat proof. A further fibre supplies the exact global interval of ordinary triple counts at fixed size b. In the last spare fibre take precisely b−g sites from a fixed b-point poor template; its ordinary triple count is no greater than the full poor count. Together with the local fibre G these sets have exactly

    (n−3)b + b + (b−g) + g = (n−1)b = a.

The spare, local and global-filling fibres each have absolute unnormalized Fourier coefficient at most b for every real frequency. Replacing all three by their desired reference means costs at most 6b uniformly, absorbed by ηmb. This remains true for all rounding choices with the same random shifts on the n−3 standard fibres. The centered interval density is a/N; omitting a whole lower label from the uniform b-per-fibre comparison changes the reference sum by at most b.

No unrestricted ordinary triple joins distinct lower seeds. The local contribution g²=o(H_N(a)), the spare contribution is at most one poor-template count, and the lower endpoint of the global filling interval is O(b³/P)=o(H_N(a)) since H_N(a) is comparable to ηm b³/P, up to constants depending on d. The rich and poor endpoint signs of the standard fibre construction therefore persist. During the exchanges in a single standard fibre, the change in its triple count is at most 3(b−1)/2. The filling fibre has a consecutive integer count interval of width comparable to b³/P, much larger than b. For each choice of all the local roundings, the combined attainable global counts contain floor H_N(a) and ceil H_N(a). All sets belong to the same k-free envelope and retain the continuous Fourier estimate.

In particular, for any fixed L₀ one may prescribe all inclusion counts with diameter <L₀ that are compatible with k-freeness. Inclusion–exclusion and the O_{L₀}(1) possible boundary occurrences then give total variation O_{L₀}(1/N) for windows of width L₀<k, and Θ_{L₀}(β^k) for widths L₀≥k. The latter order is forced by the zero probability of a run of k occupied sites. The continuous Fourier estimate holds at the same time.
