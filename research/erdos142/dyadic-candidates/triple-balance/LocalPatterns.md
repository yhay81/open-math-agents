# Exact local pattern counts together with the total triple count

Fix k≥4. A pattern is a finite set P of integer offsets normalized by min P=0. Its count c_P(A) is the number of translates x+P⊆A. Let 𝒫 be a fixed finite family of distinct patterns, each k-free and with at least two points. Write q=max{|P|:P∈𝒫}. For |A|=a in [0,N), the uniform fixed-size expectation is

    H_P(a)=(N−max P) (a)_{|P|}/(N)_{|P|}.

For every sufficiently large integer N there are a common k-free envelope Z and a₀≥rₖ(N)exp(−C√(1+log(N/rₖ(N)))) such that for a=a₀ **each local count c_P(A) can independently be assigned either its lower or its upper nearest integer, and the total unrestricted ordinary triple count can independently be assigned floor H(a) or ceil H(a)**. Here “lower or upper” means floor or ceiling. Each resulting A⊊Z has exactly a sites. For any fixed ε>0 the same Z works for all N^(1−1/q+ε)≤a≤a₀, whenever this range is nonempty. The constants and the starting N may depend on the finite family. A pattern containing a k-progression always has zero count. Since at a₀ its fixed-size expectation would grow without bound, this gives the necessary and sufficient condition on a fixed family to match all its inclusion counts.

## Construction

Put D=max_{P∈𝒫} max P. Build the main rich/poor set and the integer triple-count cells of [ExactTripleCounts.md](ExactTripleCounts.md) at a scale N′=floor(N/2^s), with fixed 2^s≥32(D+1). Dilate their positions by D+1. The resulting domain is contained in the first eighth of [0,N), and contains no translate of any P, because all its distinct sites are more than D apart. Dilation preserves all ordinary triple counts and the absence of k-progressions. Its rich/poor comparison with the benchmark H_N(v) for [0,N) still holds with factors 100 and 1/100: H_{N′}(v)/H_N(v) tends to N/N′, and the Markov estimate in the poor-set construction gives any prescribed positive constant by increasing N. Likewise rₖ(N′)≥rₖ(N)/(2^s+1) by partition, for sufficiently large N. The auxiliary counting cells retain the same bounds b/W→0 and W=N^o(1). Take a₀ as the size of the resulting poor set.

For the local patterns, take an extremal k-free label set on an interval of length floor(N/(64(D+1))). Its size is at least a fixed positive multiple of rₖ(N), by partitioning [0,N) into intervals of this length (and a final shorter interval). Place a copy of its assigned P above a label z using sites floor(N/2)+4(D+1)z+u for u∈P. The resulting family fits in an interval of width N/8 for sufficiently large N. Different local cells have separation >D, so any local pattern instance belongs to one cell. Each k-progression is confined to one cell: its label coordinates have zero second differences by the no-carry estimate 2D<4(D+1). A nonconstant label progression would contradict the k-free label set, while each individual P is k-free. The gap between the main domain and the local domain exceeds both their widths, preventing all mixed ordinary triples and longer progressions as well as all mixed local patterns.

It suffices to reserve ceil H_P(a₀) labelled cells of type P for each P. This allocation is possible since their total is O_𝒫(1+N(a₀/N)²)=o(a₀), while there are ≫_𝒫 rₖ(N) labels. Take Z to contain all of the reserved local cells, the full auxiliary cells of the integer construction, and the main set X. Their common union is k-free even though the different sets A will make different choices.

Write β=a/N. Assign the desired integer c_P in decreasing order of |P|. If two normalized patterns have equal size, one is a translate inside the other only when they are equal. Thus a cell of type P provides precisely one new P and no new same-size pattern. Previously used larger cells contribute at most O_𝒫(1+Nβ^{|P|+1}) instances of P. This is o(H_P(a)), since β→0 and Nβ^q→∞ uniformly over the stated sizes. Fill exactly the remaining number of P cells. This inductively achieves all desired integers without exceeding the reserved counts. The local part has g=O_𝒫(Nβ²+1)=o(a) points. Its ordinary triple count t is bounded by g², so

    t/H_N(a)=O_𝒫(β+1/H_N(a))=o(1).

Here H_N(a)→∞ throughout the stated range, including the smallest possible q=2. These estimates are uniform in the choices of rounding.

Using the integer construction at size a, earmark h=ceil(2a/W) heavy adjustment cells and the W−1 unit cells. Their fixed number of sites is g′=o(a), uniformly in the specified range. The needed main size v=a−g−g′ is asymptotic to a, and v≤a₀. As in the integer construction, the main path joins a v-set with T<H_N(v)/100 to one with T>100H_N(v); adjacent values differ by at most 3(v−1)/2. The adjustment cells fill a consecutive interval starting at zero of width at least 2a. Therefore the attainable total counts at size a include all integers from t+T_low to t+T_high. These include both floor H_N(a) and ceil H_N(a). They also include every integer from floor(H_N(a)/2) through ceil(2H_N(a)). All these choices preserve the assigned local counts.

## Empirical laws of fixed-length windows

Fix a positive window length L. Apply the theorem to all normalized k-free patterns with between two and L sites and diameter at most L−1. For a fixed A at size a=a₀, choose a uniform window start in [0,N−L]. Compare the distribution of its length-L zero/one word to the distribution on that word induced by a uniform a-subset of [0,N). For any subset of offsets, its all-ones count restricted to valid window starts differs from the unrestricted translate count by at most O_L(1) at the two boundaries. The exact and random counts both contain the empty pattern deterministically; singleton counts differ by O_L(1). For k-free subsets of offsets, the difference in their inclusion probabilities is O_L(1/N). For a subset that contains a forbidden k-progression, the actual inclusion probability is zero and the random one is at most (a)_k/(N)_k≤β^k.

Every specified binary word is an alternating sum of inclusion events on its subsets and supersets, by expanding its zero requirements. Summing the resulting bounds over the finitely many words yields total variation distance O_L(1/N) when L<k, and O_L(β^k+1/N) when L≥k. For L≥k the event that the first k positions are occupied has probability zero in A and exactly (a)_k/(N)_k under the reference distribution. In particular the distance is Θ_L(β^k) at a=a₀=N^(1−o(1)), attaining the smallest possible order in that case.

For fixed integer cube directions h₁,h₂,h₃, if the set of their eight subset sums avoids a k-progression, all of its subpatterns do so. After translation into a fixed window, each of these inclusion probabilities is accurate to O_h(1/N), including any repeated vertices (which can be collapsed using the zero/one condition). Multilinear expansion gives the same accuracy for the local centered cube average versus the fixed-size model.

## The global uniformity norm when k=4

Let a/N=β=N^(−o(1)) as above. By Bertrand choose a prime p between 4N and 8N. Embed [0,N) in the prime cyclic group and use the normalized Gowers norm. In a cyclic progression whose sites lie in [0,N), successive ordinary differences are congruent mod p and lie in (−N,N), so they are equal as integers. Thus the normalized four-progression count of 1_A is a/p², whereas that of β1_[0,N) is at least cβ⁴, by restricting start and step to positive subintervals of lengths comparable to N that stay inside [0,N). Replacing one of the four bounded factors at a time, the generalized von Neumann inequality bounds the difference by 4‖1_A−β1_[0,N)‖_{U³(ℤ/p)}. Therefore this norm is ≫β⁴ despite the local cube agreements. For fixed k, the same argument with k factors gives the corresponding U^{k−1} lower bound ≫ₖβ^k. This last conclusion uses the usual primality and p>k conditions in the generalized von Neumann inequality. [Green and Tao, Section 5, discussing Gowers’ bounded generalised von Neumann theorem](https://people.maths.ox.ac.uk/tillmann/GreenTao.pdf#page=11)

## A quantitative global contrast for the very same sets

The local theorem also permits substantially larger normalized Gowers norms than the preceding universal lower bound. Write Δ=log(N/rₖ(N)) and K=ceil(exp(√Δ))+D+1. Replace the main scale by N′=floor(N/(32K)) and dilate this part by K. The local tests are still absent there, and the main and local domains remain separated. In the construction at scale N′, the raw rich-set density β′=|X|/N′ satisfies

    c exp(−Δ) ≤ β′ ≤ C K exp(−Δ)

by partition for the lower side and monotonicity of interval ranks for the upper side. Since Δ→∞ and Δ=O(√log N), we have K=N^o(1) and β′→0. At the thinning step the probability estimate for obtaining a count below H_N(|Y|)/100 now incurs a factor O(K), since H_{N′}(|Y|)/H_N(|Y|)=O(K). It is still O(Kβ′/μ²)=exp(−Δ+O(√Δ))=o(1). The rich margin only increases. Shrinking the ambient scale costs another factor O(K) in the size guarantee; this is already within exp(O(√Δ)). The cell capacity estimates hold at N′, with a₀≤N′ and log N′∼log N. Consequently all the preceding results at a=a₀ and throughout the stated range persist.

Outside the auxiliary local copies, all a−g=(1−o(1))a selected sites have the form Kx with 0≤x<N′. Fix a prime p between 4N and 8N. For each 1≤l<K choose an integer frequency r nearest to p l/K. The main phases differ from integers by at most (KN′)/(2p)<1/64. The g exceptional phases have total modulus at most g, while the unnormalized Fourier coefficient of 1_[0,N) is O(K) by the geometric-series bound sin(πr/p)≫1/K. Thus the normalized transform of 1_A−β1_[0,N) has size at least cβ at each of K−1 distinct nonzero frequencies.

More directly, let s≥2 be a fixed integer and choose a prime q′ between 4N′ and 8N′. View the compressed set A′ of a−g indices in [0,N′) in ℤ/q′. In the normalized U^s norm one has ‖1_A′‖_{U^s}≥|A′|/q′, by iterative Cauchy–Schwarz. Every contributing additive s-cube in that prime group has all vertices in [0,N′), so the mixed second differences on its square faces vanish over the integers: their absolute values are <2N′<q′. The values at the vertices therefore form an ordinary integer cube. Dilating it by K gives a cube in A inside ℤ/p; this map is injective on counted cubes since the tuple of vertices determines the cube. Counting ordered cubes, with all degeneracies included, gives

    p^{s+1} ‖1_A‖_{U^s}^{2^s} ≥ (q′)^{s+1} (|A′|/q′)^{2^s}.

The triangle inequality and ‖1_[0,N)‖_{U^s}≤1 imply

    ‖1_A−β1_[0,N)‖_{U^s} ≥ c_s β K^{1−(s+1)/2^s} − β.

In particular the relative U² and U³ norms dominate constant multiples of exp(√Δ/4) and exp(√Δ/2). These are properties of the constructed sets with exact global triple counts and optimal fixed-window statistics.
