# Large progression-free sets with relative Gowers uniformity

Let N tend to infinity through powers of two. Fix integers s≥2 and k≥2^(s−1)+1, and put

    r = r_k(N),    D = log(N/r),    b = 1/ceil(log₂ k),    v = 2^s.

There exist ordinary k-progression-free sets A⊂[0,N), of density α=|A|/N, with

    D ≤ log(1/α) ≤ D + C_k,s (1+D)^b,
    ‖1_A − α‖_{U^s(ℤ/N)} = o(α).                                  (1)

The ordinary-interval result at this endpoint holds along all integers N. At the endpoint on a dyadic N one can also take A cyclically k-free. [Dyadic prime-free seed proof](DyadicEndpoint.md) When k≥2^(s−1)+2 and N is dyadic, one can require that A is cyclically k-free in ℤ/N, even for steps of order less than k, and obtain the relative bound exp(−c_k,s D^b) in (1). For example, on every sufficiently large dyadic interval a four-free set can meet the logarithmic optimum to O(√D) while its normalized additive energy N E(A)/|A|⁴ tends to one. A five-free set can have relative U³ tending to zero with a loss O(D^(1/3)) in the logarithmic deficit. The upper inequality in (1) compares two extremal quantities; evaluating D itself remains open.

Bennett and Bohman proved relative U^s uniformity for the random greedy process on prime cyclic groups at k=2^(s−1)+1. We use their set as the starting point in the endpoint argument. The proof below uses many independent cyclic translates to increase its size until it can carry copies of a true interval extremizer. Shmerkin uses random translates of progression-free digit sets in a Fourier-decay construction for Salem sets. The standard density estimate for the intermediate fibres is Rankin's bound, in the form given by O'Bryant. [Bennett–Bohman, Corollary 2.1 and Lemma 5.1](https://arxiv.org/pdf/1308.3732#page=6) · [Shmerkin](https://arxiv.org/abs/1510.07596) · [O'Bryant](https://arxiv.org/abs/0811.3057)

## Independent translations above a cyclic set

Write a site of ℤ/(nH) as r+ny with 0≤r<n and y∈ℤ/H. For each r in a cyclically k-free B⊂ℤ/n, put an independent uniform translate of a fixed cyclically k-free F⊂ℤ/H above r. A nonzero-step progression in the resulting S would project to one in B unless its step vanishes modulo n. In the latter case a single translated F excludes it. Taking F to be an ordinary k-free set inside [0,H/8) gives the cyclic property: in the original short interval every consecutive second difference has absolute value <H and hence vanishes in the integers. A constant ordinary progression forces the original cyclic step to vanish.

Write β=|B|/n, γ=|F|/H and consider cubes x+ω·h for the v Boolean vectors ω. Define U(B)=‖1_B‖_{U^s}^v/β^v, and let Δ(B) denote the part of this normalized average from cubes with two equal vertices in ℤ/n. For some choice of translates we have

    U(S) ≤ U(B) + Δ(B) γ^(−v),
    Δ(S) ≤ binom(v,2) Δ(B)/(H γ^v).                                 (2)

Indeed distinct occupied low labels give expected product γ^v, whatever the carries in the high coordinates. For repeated occupied labels bound that product by one. The second bound holds deterministically: conditional on any fixed low cube with a repeated label, a fixed candidate pair of coincident vertices upstairs imposes one signed relation on the high increments. It has probability 1/H because a coefficient is ±1. A union bound and dropping all high occupancy tests give (2). Cardinality is exactly βγnH, independently of the choices.

A U(B) bound also controls centering. For nonnegative f of mean α, let t=‖f‖_{U^s}/α≥1. Expanding both cube powers for f+α and f−α cancels odd terms in their sum. The cube Cauchy–Schwarz inequality bounds each remaining mixed term, giving

    ‖f−α‖_{U^s}^v / α^v ≤ (t+1)^v + (t−1)^v − 2^v.

Here ‖f+α‖≥2α uses its mean. Thus an excess U(B)−1 of size ε≤1 gives a centered relative norm O_s(ε^(1/v)).

## The prime starting set at the endpoint

Let k₀=2^(s−1)+1. On a sufficiently large prime modulus m, Bennett–Bohman's process at its stated stopping size has deterministic density π comparable to (log m/m)^(1/(k₀−1)); it avoids k₀-progressions, and hence avoids k-progressions for k≥k₀. Their corollary gives U(B)=1+o(1) with high probability, by the triangle inequality. One can choose B at the same time with Δ(B)≤(log m)^(−1/2) times an absolute constant depending on s. In fact, for a fixed set of t≤v distinct sites the probability of inclusion is O_s(π^t) by their Lemma 5.1; sets containing a forbidden edge have probability zero. These estimates concern the fixed time in their proof. [Bennett–Bohman, pages 8–9 and 20](https://arxiv.org/pdf/1308.3732#page=9)

A vertex collision imposes a nonzero relation among the s increments with coefficients in {−1,0,1}. Its probability is 1/m. If the relations span only one rational dimension, each class of equivalent Boolean vertices lies on a real line, which meets the Boolean cube in at most two points. Thus there are at least v/2 distinct sites. If there are fewer, two independent relations hold; a nonzero 2 by 2 minor is ±1 or ±2, so their probability is O(1/m²), also on any dyadic modulus. There are finitely many relations for fixed s. Bounding the product for t distinct occupied sites by its inclusion probability gives

    E Δ(B) ≪_s m⁻¹ π^(−v/2) + m⁻² π^(1−v) ≪_s 1/log m.

Markov gives the required choice together with relative uniformity.

## Reaching the extremal scale

By Szemerédi, D tends to infinity. The Rankin bound gives D≪_k (log N)^b and supplies a cyclically k-free set on any modulus H of density γ≥exp(−C_k(1+log H)^b) by the short-interval construction above. Start with a prime m between exp(D^b) and twice that quantity. Its logarithmic density loss is O(D^b). Take a conservative initial L tending to infinity such that Δ(B)≤exp(−L), for example L=(log log m)/3.

While L<(v+2)D, take H an integer with log H=t+O(1), where

    t = min{(2v+8)D, c L^(1/b)}.

Choose the fixed c>0 small enough that v log(1/γ)≤L/2. Equation (2) adds at most exp(−L/2) to the normalized cube count and permits replacing L by L+t/2. The latter inequality absorbs the fixed binomial factor because b<1 and t tends to infinity. The uncapped t values increase by at least a factor of two once L is large. A capped step finishes the loop. The sum of all t is O(D) and the sum of their b-th powers is O(D^b). The resulting modulus q has log q=O(D), the retained density β is at least exp(−O(D^b)), Δ≤exp(−(v+2)D), and the sum of the cube errors is o(1).

Set P=floor(N/q) and n=qP. Then n/N→1. Partition [0,N) into intervals of length floor(P/8), with one possible shorter remainder. One of these intervals in a true extremizer has density at least c exp(−D) relative to P. Translate its ordinary k-free sites into [0,P/8). At the final lift this gives γ≥c exp(−D); (2) adds o(1) even for this choice of F. The output A₀ is cyclically k-free in ℤ/n, has size at least r exp(−O(D^b)), and its normalized indicator ν has mean one with ‖ν−1‖_{U^s(ℤ/n)}=o(1). It is also ordinary k-free on [0,N). The following modulus comparison proves (1) with the precise modulus N for the norm.

## Moving the norm to the full interval

If n≤N, n/N→1 and nonnegative functions ν on ℤ/n have mean one and ‖ν−1‖_{U^s}=o(1), extend each ν by zero from [0,n) to [0,N). The extended function has mean n/N and uncentered U^s power at most 1+o(1).

For any offsets t_ω∈ℤ/n, weight the distribution of (x/n,h₁/n,…,h_s/n) in the unit parameter torus by the nonnegative product of ν(x+ω·h+t_ω) over all vertices. These measures converge weakly to Haar, uniformly in the offsets. To verify this, test each fixed Fourier character of the parameters. It factors over the vertices 0,e₁,…,e_s since hᵢ=(x+hᵢ)−x. Telescope each shifted ν to 1 in turn. Cube Cauchy–Schwarz bounds every error by ‖ν−1‖_{U^s} times (1+o(1))^(v−1); multiplication by a linear character preserves this norm for s≥2. Fourier approximation on the torus and the bounded total masses give weak convergence. In particular it applies to polytopes with boundaries of Lebesgue measure zero, and to sequences of such cells converging off finitely many hyperplanes.

In a cube on ℤ/N represent all s+1 parameters by integers in [0,N). Split by whether each parameter is ≥n, subtracting n from it when needed, and by the integer parts c_ω=floor((x+ω·h)/N) in the original representatives. In each cell the product of zero extensions is at most the product of the n-periodic factors with offsets −c_ω N. All these restrictions are polytopes in the normalized representatives, with facet locations converging because N/n→1. The cells with a subtracted n lie in shrinking boundary strips and give o(1). The limiting interiors of the remaining cells partition the unit cube, apart from their null boundaries. Summing the weak-limit upper bounds gives at most one, with the common averaging prefactor (n/N)^(s+1)→1. Centering as above proves the claim. This modulus comparison supplies ordinary k-freeness on the whole interval; the construction itself is cyclically k-free at n.

## A quantitative construction on dyadic groups for k≥2^(s−1)+2

Choose θ strictly between 1/(k−1) and 2/v, put H and M equal to powers of two with log H=(v+3)D+O(1) and log M=C₀D^b+O(1), and write q=MH. For all sufficiently large dyadic N, q divides N. In ℤ/M choose independent Bernoulli labels of probability π=M^(−θ). At each selected label use an independent translate of the preceding short-interval k-free F on ℤ/H, of density γ≥exp(−C_k(1+log H)^b). For the resulting S₊ the expected uncentered cube power, divided by (πγ)^v, is at most

    1 + O_s(M⁻¹π^(−v/2)γ^(−v) + M⁻²π^(−v)γ^(−v)).

Indeed cubes with v distinct low labels have product mean (πγ)^v. The same collision ranks used at the endpoint bound the other two terms, using π^t for t distinct low labels. Since θ<2/v, a sufficiently large C₀ gives an error exp(−cD^b). The excess ‖1_S₊‖_{U^s}^v−density(S₊)^v is nonnegative, and Jensen bounds the expectation of its second term below by (πγ)^v. Markov thus bounds the excess with probability tending to one, after decreasing c. By the binomial variance the number of selected labels is Mπ(1+O(M^(−c′))) with high probability for some c′>0.

The expected number of selected nonconstant k-progressions on the low modulus divided by Mπ is O_k(Mπ^(k−1)+π). Steps of order at least k give the first term, and the O_k(1) steps with smaller order require at least two selected sites. Both errors decay by a fixed power of M. With high probability one can delete one entire selected fibre per such progression and lose at most this fractional size to a smaller positive power. Uncentered cube counts decrease under deletion. The resulting cyclically k-free B on ℤ/q has β≥exp(−O(D^b)), U(B)≤1+exp(−cD^b) after adjusting c, and Δ(B)≤O_s(1/(qβ^v)) by the unweighted collision bound. Lift once more with the actual extremal template in [0,N/(8q)), of density at least a constant times exp(−D). The last collision error is O_s(1/(qβ^vγ_final^v))=exp(−Ω(D)). Centering completes the quantitative assertion.

The quantitative modulus comparison in equation (6) of the linked note also gives the supercritical exponential rate on all integer intervals when the norm is taken modulo their exact length. [Quantitative modulus comparison](../triple-balance/UniformExactTriples.md)

The arguments in this note are paper proofs. The first-crossing reduction about the exact three-term count and its Lean components are documented separately. [Exact three-term counts](../triple-balance/ExactTripleCounts.md) · [Higher uniformity forced by progression avoidance](../triple-balance/UniformityLower.md)
