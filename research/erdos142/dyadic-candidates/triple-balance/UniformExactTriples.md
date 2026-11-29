# Exact ordinary triple counts and relative cyclic U² uniformity

Fix an integer k≥4. Let N be a sufficiently large power of two. Write r=rₖ(N) for the ordinary interval extremum, D=log(N/r), θ=1/ceil(log₂ k), and H_N(a)=T([0,N))(a)₃/(N)₃ where T counts the nonconstant ordinary triples of positive difference. There is an integer a≥r exp(−C D^θ) and a common cyclic k-progression-free envelope in Z/N such that each of the two integers bracketing H_N(a) is attained by T(A) for an a-point subset of that envelope satisfying

    ‖1_A−a/N‖_{U²(Z/N)} ≤ (a/N) exp(−c D^θ).

Represent residues by 0,…,N−1 when counting ordinary triples. In this note, cyclic k-free prohibits a progression with every nonzero difference, including differences of order smaller than k. We also obtain every fixed compatible local inclusion count with its independently chosen floor or ceiling, as detailed below. Constants may depend on k and on the fixed family of local tests. We use the classical Behrend estimate r₃(n)≥n exp(−C_B√log n), and D→∞ by Szemerédi's theorem.

## A fibre with relative U² and bounded cyclic three-point density

The high fibre needed below has the following two properties on a dyadic group Z/P. Put D_P=log(P/rₖ(P)). There is a cyclic k-free F of density σ≥exp(−D_P−C D_P^θ) with

    Σ_{ξ≠0}|F̂(ξ)|⁴ ≤ ε σ⁴,       ε=exp(−c_F D_P^θ),
    T_cyc(F)=Σ_{x,d}1_F(x)1_F(x+d)1_F(x+2d) ≤ C P² σ³.        (1)

Fourier transforms use normalized counting measure. Here and below a set in a Fourier expression means its indicator. The second estimate is worth checking together with the usual random-fibre proof of the first one.

For dyadic Q,P′, a lower set B⊂Z/Q of size m and a higher set S⊂Z/P′ of size b, form G⊂Z/(QP′) from residues r+Qy, r∈B, y∈S+t_r, where the translations are independent and uniform. Its density is γ=(m/Q)(b/P′). Write R₂(B)=Σ|B̂|⁴/(m/Q)⁴. Direct Fourier expansion gives

    E R₂(G) ≤ R₂(B) + C(Q/m²) R₂(S)
             ≤ R₂(B) + C(Q/m²)(P′/b).                          (2)

Indeed at a frequency t mod QP′ let j=t mod P′. For j=0 only the old Fourier coefficients appear, scaled by b/P′. For j≠0 the normalized coefficient is Ŝ(j)/Q times the sum of m independent mean-zero unit phases times deterministic unit phases. Its fourth moment is ≤C m², including order-two characters. Sum over the Q lifts and use Σ|Ŝ|⁴≤(b/P′)³. All terms of R₂ beyond its constant term are nonnegative.

If B forbids antipodal pairs, a cyclic triple not contained in a single lower residue has three distinct lower labels. Conditional expectation over shifts therefore gives the simple count bound

    E T_cyc(G) ≤ (P′)² (b/P′)³ T_cyc(B) + m T_cyc(S).          (3)

There are (P′)² equally weighted high coordinate pairs over each lower pair in the first term. In the second term the lower step vanishes, so all high pairs give precisely the cyclic triple count in one translated copy. The simple inequality T_cyc(S)≤2b² (in fact b² by choosing first and middle) suffices when P′/b is affordable. The relative size of the second term after dividing by (QP′)²γ³ is ≤2(Q/m²)(P′/b).

Here are parameters verifying (1). Split P into successive dyadic factors K, J and P/(KJ), where log K≈C₁ D_P^θ and log J≈C₂ D_P with C₂>2. Choose their integer exponents by rounding down. These factors fit because D_P=O(√log P). In Z/K retain points independently with probability π=K^(−2/5). With high probability the count equals Kπ(1+O(K^(−c₀))). The nonzero fourth powers of the normalized Fourier transform have total expectation O(π²/K), by the same fourth-moment expansion for independent centered Bernoulli variables, including its O(π/K²) diagonal. The expected relative loss from erasing one site per nonconstant cyclic four-term progression is O(Kπ³+π)=O(K^(−1/5)). Progressions with fewer than four distinct sites have order two in this dyadic group. Also E T_cyc≤K²π³+O(Kπ²+Kπ). Markov and the size bound yield one four-free B with relative energy 1+O(K^(−c₀)), density comparable to π, and T_cyc(B)≤C K²π³. In obtaining the energy bound after erasure use monotonicity of the unnormalized cube count, together with the relative bound on the number erased.

For the middle fibre take an ordinary k-free Rankin set on [0,J/8) with density δ≥exp(−C_k(log J)^θ) in Z/J. Short support makes it cyclically k-free: consecutive second differences vanish modulo J and have absolute value below J. The bound T_cyc(S)≤b² in (3) applies independently of its internal triple count. The density exponent is [O’Bryant, Theorem 1, with forbidden polynomial degree one](https://arxiv.org/pdf/0811.3057#page=3). In (2),(3) the extra upper bound is C K^(−1/5)/δ. Choosing C₁ sufficiently large makes this ≤exp(−c D_P^θ). For the last fibre use a k-free ordinary extremizer on [0,P/(8KJ)); its relative density δ′ inside Z/(P/(KJ)) is at least c exp(−D_P), by partitioning the original interval at this short scale. Short support implies cyclic k-freeness: every consecutive second difference of the representatives vanishes as an integer, so a nonconstant modular progression would be an ordinary progression or its reversal. The middle-set density is exp(−O(D_P^θ)), so the final extra upper bound in (2),(3) is ≤exp(−C₂D_P+D_P+O(D_P^θ)). At each stage apply Markov to the nonnegative excess R₂−1 (using, for example, ten times its upper expectation) and to T_cyc (using ten times its upper expectation); a common choice of shifts exists. An antipodal pair in any of these product sets would project either to a nonconstant cyclic four-term or k-term progression in the lower set, or to such a progression in one high fibre. This proves (1), including absence of antipodal pairs in the intermediate lower sets. All applications of products of cyclic groups here mean the digit map r+Qy, so no coprimality condition is involved.

## Two correlated lower sets whose triple counts straddle their mean

Now take M a power of two with log M=C₃ D^θ+O(1), P=N/M. Block partition and inclusion give D−log M≤D_P≤D. Fix τ=exp(−c₁ D^θ), with c₁ so small that ε^(1/4)=o(τ⁵). Take C₃ sufficiently large for the powers of M below, for example M^(−1/100)=o(τ⁸). Let π=M^(−2/5), π₀=π(1−3τ), and φ(r)=cos(2πr/M)+cos(4πr/M). Use independent uniforms U_r. Include r in C_raw when U_r≤π and in B_raw,± when U_r≤π₀(1±τφ(r)). The latter two sets are subsets of C_raw.

For the cyclic triples with all three labels distinct, the expected counts in the two smaller sets are

    M² π₀³ (1±τ³/4+O(1/M)).

Over all ordered (x,d), using the product of the three selection probabilities, the linear and quadratic terms vanish by elementary character orthogonality for frequencies ±1,±2 and large M. The cubic term is Σ φ̂(j)² φ̂(−2j)=1/4. Removing the O(M) pairs with repetitions from this deterministic product costs O(Mπ₀³). The variance of the distinct-label count is O(M³π⁵+M²π³). Indeed, at most O(M³) ordered pairs of triples share a point and O(M²) share two or more; two specified points determine only boundedly many triples also in a dyadic cyclic group. Disjoint triples are independent. The ratios of these variances to M⁴π⁶ are negative powers of M, as are the corresponding relative size variances. The raw sizes are Mπ₀(1+o(τ⁴)) and both triple-count ratios have error o(τ⁴) simultaneously with high probability.

The maximum number of proper triples incident with any specified vertex of C_raw is O(Mπ²), with probability tending to one. For fixed vertex, the other two form a graph of maximum degree O(1), with bounded multiplicities. Partition its edges greedily into O(1) matchings. On each matching the events of both endpoints being present are independent, and Mπ²=M^(1/5)≫log M. Chernoff and a union bound give the assertion, whether or not the specified vertex belongs to C_raw.

Reserve the symbol 0 for an integer correction. From C_raw remove 0, the antipode of 0, one point of every remaining proper triple involving 0 and other selected symbols, and one point from each nonconstant cyclic four-term progression. This costs o(τ⁴ Mπ) sites with high probability: the expected costs are O(1+Mπ²) for protection and O(M²π⁴+Mπ²) for the progressions. The restriction of both smaller sets uses the same removals. Discard additional points only in the larger of these two smaller sets until both have size n, obtaining B₋ and B₊. Relative to their respective original sizes all these changes are o(τ⁴). The degree bound controls every count lost. Hence in the common cleaned set C, writing c=|C|,

    n/(Mπ₀)=1+o(τ⁴),       n/c=1−O(τ),
    T_distinct(B±)/(n³/M)=1±τ³/4+o(τ³).                          (4)

The good event can also require R₂(C)=1+o(τ²): the preceding fourth-moment bound for C_raw and monotonicity under all common deletions give this with high probability. Only trimming the two subsets, not C, may differ between signs. The union C∪{0} is cyclic four-free. Any progression meeting 0 and C gives a mixed three-term progression involving 0, or an antipodal pair, both excluded.

## A weighted triple variance estimate

Let K:Z/P×Z/P→ℂ satisfy |K|≤1. Let t₀,t₁,t₂ be independent uniform residues and write

    Z=E_{x,d} K(x,d) F(x+t₀) F(x+d+t₁) F(x+2d+t₂).

Its mean is σ³ E K. Its standard deviation is at most Cσ³ ε^(1/4). To prove this, take the Fourier transform in the three translation variables. The coefficient at (i,j,k′) has absolute value

    |F̂(i) F̂(j) F̂(k′) K̂(−i−j−k′,−j−2k′)|.

For fixed u=i+j+k′ and v=j+2k′ write i=u−v+t, j=v−2t, k′=t. Exclude the zero frequency triple. At least one of the three factors |F̂|² is ≤σ²√ε. After bounding that factor, sum the product of the other two squared factors over t by Cauchy–Schwarz. Their parameter maps have multiplicity at most two and Σ|F̂|⁴≤2σ⁴, so this sum is O(σ⁴). There are three choices of the bounded factor. Finally Σ_{u,v}|K̂(u,v)|²≤1. Parseval now gives Var Z≤Cσ⁶√ε. Arbitrary fixed offsets to the high coordinates just change the origins of the independent translations.

Place one independently shifted copy of F in every low label r∈C, making the common core envelope X⊂Z/N. Set b=|F|, a_c=nb. Equations (1),(2) imply E R₂(X)≤R₂(C)+O(M/c²)R₂(F)=1+o(τ²), so R₂(X)≤1+o(τ) with probability tending to one. Write X± for the union of the fibres with low labels in B±. For each ordered proper lower triple (r,r+d₀,r+2d₀), take d₀ in [0,M). The global first site and difference are r+Mx and d₀+Md, with x,d in [0,P). Translate the high coordinates of the middle and last sites by their deterministic carries. The kernel for this ordered lower pair is

    K(x,d)=1_{d₀+Md>0, r+Mx+2(d₀+Md)<N}.

Uniformly in r,d₀, its mean is 1/4+O(1/P). The number of lattice points differs from that in x+2d<P by O(P), and Σ_{0≤d<P/2}(P−2d)=P²/4+O(P). Each positive-difference ordinary triple is counted once by its first point and step. The weighted variance lemma and the triangle inequality therefore bound the expected sum of absolute errors over all proper lower triples in each B± by O(ε^(1/4)σ³ P² T_distinct(B±)). Independence between different triples is unnecessary. By Markov one can arrange total relative error o(τ³) for both endpoints together with the envelope energy bound.

Any triple with repeated low labels either lies in one fibre or uses an antipodal pair, impossible in C. The one-fibre totals are at most n T_cyc(F)≤C nσ³P². Dividing by the main scale (n³/M)σ³P² gives O(M/n²)=o(τ³). Since H_N(a_c)=(1+O(1/a_c+1/N))a_c³/(4N), (4) now yields

    T(X±) / H_N(a_c) = 1±τ³/4+o(τ³).                              (5)

Every a_c-point subset S of X satisfies R₂(S)≤(c/n)⁴R₂(X)≤1+O(τ), by monotonicity of the parallelogram count. Equivalently ‖1_S−a_c/N‖_{U²}≤C τ^(1/4) a_c/N. This estimate holds for every intermediate set in any exchange path between X₋ and X₊.

## Exact integer correction without losing relative uniformity

Use the protected residue 0 for the correction, with all its high sites in [0,P/8). Let ℓ=floor(exp(K₀√log N)) for a sufficiently large constant K₀. The finite separated-copy and unit-cell construction supplies a common four-free cell Q⊂[0,ℓ) with two choices of the same b₀≤ℓ points having 0 or W triples, where

    ℓ² exp(−C√log ℓ) ≤ W ≤ ℓ².

For clarity, take a three-free B of size b₀=r₃(floor(ℓ/32)); among triples of its sites choose a most frequent x+z−2y. Three translated copies with gaps exceeding their widths realize at least b₀³/(4 floor(ℓ/32)+1) triples and remain four-free. A uniformly random b₀-sample retains a fixed positive fraction of these on average, while the original B is a choice with zero. The unit cell {0,1,2,4} has three-point options worth zero or one triple. Further details and the small Lean lemmas accompany [the finite cell proof](ExactTripleCounts.md).

Take h=ceil(2a_c/W) large cells and W−1 unit cells. Place them at distinct scales 4ℓz with three-free ordinary labels z in [0,floor(P/(64ℓ))). All mixed triples are impossible because the within-cell second difference has magnitude ≤2ℓ; a triple would force a progression of upper labels. The whole correction envelope is cyclic four-free by its short support. Behrend supplies enough labels: their number is at least (P/ℓ)exp(−C_B′√log N). Multiplication by W gives much more than N once K₀ is sufficiently large, since M=exp(O(D^θ))=exp(o(√log N)). Also W=N^o(1). Every integer between zero and hW+W−1 is realized at fixed cardinality

    g=hb₀+3(W−1),    g/a_c ≤ exp(−K₀√log N+O(√log ℓ))+N^(−1+o(1)).

The implicit factor multiplying the exponential is absolute up to harmless fixed constants. Every ordinary triple meeting both the main set and correction would project to a forbidden mixed triple at 0. Every nonconstant cyclic k-AP in the full envelope would project to a forbidden nonconstant cyclic k-AP or have all its labels equal, forcing a k-AP in a single high template. Thus the entire union of all available cells and X is cyclic k-free.

Set a=a_c+g. By (5), H_N(a) lies strictly between the two endpoint counts, with margins tending to infinity. A single exchange in an a_c-subset of X changes its triple count by at most 3(a_c−1)/2. Indeed each point belongs to at most a_c−1 triples as an endpoint and (a_c−1)/2 as a midpoint. The count lost and count gained both lie between these bounds, so their difference is bounded by the same quantity. Adjoining the correction realizes an interval of hW+W consecutive integers over each path vertex. Adjacent intervals overlap. They contain both desired integers, and in fact every integer in a relative neighbourhood of radius τ³/5 around H_N(a) for sufficiently large N.

For any correction subset G of size g the parallelogram count is at most g³, by specifying three vertices. Hence ‖1_G−g/N‖_{U²}≤(g/N)^(3/4). Since D≤C_B√log N and a_c/N≥exp(−D−O(D^θ)), taking K₀ large enough makes (g/N)^(3/4)=o(τ a_c/N). The cyclic U² triangle inequality and the main envelope estimate give the asserted relative bound. Finally n/M=exp(−O(D^θ)), σ≥exp(−D−O(D^θ)) and a≥nb. This proves the size claim.

## Simultaneous local tests

Fix a finite family of distinct translation classes of ordinary k-free integer patterns, each with at least two sites. Normalize them to have minimum zero and maximum at most d, with d fixed. The two roundings of each target (N−max H)(a)_{|H|}/(N)_{|H|} can be specified independently at the same final cardinality a as the two total-triple choices. We detail the modifications because the ordinary lower labels C must still contain the useful triples in (4).

Before making any estimates at the main scale, reserve one further symbol s=M/4. Remove all labels of C_raw within distance 2d of 0 or s. Remove one point of every pair of its labels within circular distance 2d. Protect each triple that involves 0 or s and at least one different seed whenever the circular norm of its lower second difference is at most 2d. If both special seeds occur, remove an ordinary participating label. If the only involved seeds are 0 and s, no mixed tuple meets this criterion once M>16d. For tuples with one fixed special label and two different random labels the expected cost is O_d(Mπ²); repeating one random label gives O_d(1) candidates because the relevant coefficient is ±1 or ±2. If two different special labels occur there are also only O_d(1) possible ordinary labels. Close pairs cost O_d(Mπ²) deletions in expectation. Thus the entire extra cost remains o(τ⁴Mπ) with high probability. These erasures add to the previous construction; (4),(5), the common energy bound, and the absence of progressions connecting the correction survive. The seeds in C may retain arbitrarily many triples not involving the two protected seeds.

Calculate a=a_c+g using the resulting n and the unchanged correction formula; all local targets now use this declared a and β=a/N. In the fibre of s insert cells of the form Mv+s+H. For each test H reserve ceil((N−max H)(a)_{|H|}/(N)_{|H|}) distinct upper labels v inside a short k-free set E⊂[0,P/8). The total number required is O_d(Nβ²); this is o(b) since nβ≤M² exp(−D)·O(1)=o(1), and bₑ=rₖ(floor(P/8))≥cP exp(−D) need not equal b but is also more than Nβ². More directly, b≤8rₖ(floor(P/8)) by partitioning the P sites supporting F, so one such E has enough labels. Use every physical label for only one specified pattern. Insert cells in descending order of their cardinality as in [the local fibre construction](FlatLocalFibre.md). A cell contributes one of its own normalized pattern, none of any different one of the same size, and O_d(1) smaller occurrences. Previously inserted larger cells contribute O_d(Nβ^{h+1}+1)=o(Nβ^h) to an h-site test, so every required subtraction remains nonnegative. Sites in distinct cells are separated by >d. A tested pattern cannot join two lower seeds by their separation, and ordinary fibres have step M>d, so these are exactly the global local statistics.

Let G_loc be the actually selected local sites, g₂=|G_loc|=O_d(Nβ²). Their cyclic k-freeness holds also for the union of all reserved cells. If a cyclic progression uses this fibre and a different seed, one of its consecutive triples uses both kinds. The lower-seed second difference has circular norm ≤2d, contrary to protection. If all sites are in the local fibre, the site offsets in [0,d] have all consecutive second differences zero because M>2d. A nonconstant upper-label progression then contradicts cyclic k-freeness of E, which follows from short support. If the upper labels are constant, all sites occupy one copy of a k-free pattern. This also covers the case of zero lower seed step but nonzero offset step.

To preserve a exactly, shorten each main endpoint X± from a_c to a_c−g₂, taking a subset with at most its hypergeometric expectation on the poor side and at least its expectation on the rich side. This changes the two reference factors by 1+O(g₂/a_c)=1+O(β), negligible relative to τ³. The total contribution of G_loc to ordinary triples is at most g₂²=O_d(β H_N(a)). No mixed triple involves that group. The same exchange-and-correction argument applies. For every shortened main subset the energy bound changes by factor 1+O(β) before taking the fourth root. The local centered U² contribution is at most (g₂/N)^(3/4)=O_d(β^(3/2))=o(τβ). Thus all local and both total-triple choices share the same envelope, cardinality and relative U² estimate.

## All integer interval lengths

For an arbitrary large integer N, the same simultaneous result holds in an **ordinary** k-free envelope in [0,N), and the norm is taken on the actual group Z/N. The exponential relative bound is preserved after decreasing its constant. Choose M,K,J to be dyadic with logarithms C₃D^θ,C₁D^θ,C₂D+O(1), respectively, and use the high integer factor L=floor(N/(MKJ)). Set n=MKJL, P=KJL, so 0≤N−n<MKJ=exp(O(D)). All arguments on a single high cyclic group, including the weighted variance estimate, hold on arbitrary group order P or L; doubling has kernel of size at most two. Only M,K were required to be dyadic in the lower-label construction. Partitioning the actual N-interval extremizer at the short scale floor(L/8) gives high density ≥c exp(−D), so all uniform estimates above apply with this preselected D. The resulting envelope is cyclic k-free on Z/n and ordinary k-free on [0,N). The target H_N(a) differs from H_n(a) by relative O((N−n)/n+1/n), negligible compared with the crossing margin. For local targets use N in the prescribed fixed-size mean from the outset. The supply estimates are the same.

For completeness the cyclic norm comparison has the following quantitative form. Fix an integer s≥2, let d=s+1, and let ν≥0 on Z/n have mean one and ‖ν−1‖_{Uˢ}≤e≤1. Assume n≤N<2n and put λ=(N−n)/n. Extend ν by zero to the longer interval, obtaining ν′. For every integer 2≤B<n and 0<δ<1/4 with Bδ sufficiently large,

    ‖ν′‖_{Uˢ(Z/N)}^(2^s) ≤ 1+O_s(λ+δ+1/(Bδ)+e B^d).             (6)

Here the implied constant is independent of ν, N and n. To prove it, for arbitrary offsets t_ω∈Z/n define a nonnegative measure on the d-dimensional continuous torus. At the parameter grid (x/n,h₁/n,…,h_s/n) put weight n^(−d) times the product of ν(x+ω·h+t_ω) over ω∈{0,1}^s. For every integer frequency vector u with coordinate magnitudes <n, its Fourier coefficient differs from the Haar coefficient by O_s(e), uniformly in u and the offsets. A character on the parameters factors as a product of characters on vertices 0,e₁,…,e_s using hᵢ=(x+hᵢ)−x. Telescope the translated factors ν to one and apply cube Cauchy–Schwarz: multiplication by a linear character preserves Uˢ and the other factors have norm ≤1+e. On the bare grid the coefficient is the Haar coefficient at these frequencies.

For a polytope V cut out by a bounded number of hyperplanes with the cube's fixed normals, take its δ-neighbourhood V_δ in the torus sup metric. Its volume is at most vol(V)+O_s(δ), also when it crosses the boundary of the parameter cube. A product of d one-dimensional normalized Fejér kernels of degree B−1 has mass O_s(1/(Bδ)) outside the δ-neighbourhood of zero. Indeed the kernel is at most 1/(B sin²(πx)) away from zero. Its convolution with 1_{V_δ} is nonnegative and at least 1−O_s(1/(Bδ)) on V. The convolution has at most (2B)^d Fourier coefficients, each of magnitude at most one. The character estimate therefore bounds the weighted mass of V by vol(V)+O_s(δ+1/(Bδ)+eB^d).

For a Z/N cube use integer representatives for its d parameters. Split at n in each parameter; where the parameter is at least n, subtract n. Partition further by the carry vector c_ω=floor((x+ω·h)/N) using the original representatives. Each cell is a polytope with uniformly bounded face data. On the resulting n-grid its zero-extended product is bounded by the n-periodic product with offsets −c_ωN: subtracting n from an input never changes that factor modulo n. The no-subtraction cells partition the parameter unit cube, up to boundaries; their volumes sum to one. The cells with a subtraction in any coordinate occupy a strip of width ≤λ after reduction and have total volume O_s(λ), counting their bounded multiplicity. The number of cells depends only on s. Summing the preceding weighted bound and using n^d/N^d≤1 proves (6). The normalized density is n/N, so dividing by its 2^s-th power costs a further O_s(λ). For s=2 the nontrivial Fourier fourth powers are exactly the excess above density to the fourth power.

In the present application s=2, e=exp(−cD^θ), and λ=N^(−1+o(1)). Choose B=floor(e^(−1/(2d+2))) (here e denotes the error parameter, not the exponential base) and δ=B^(−1/2). Then (6) and centering give a relative bound exp(−c′D^θ) on the actual Z/N. The comparison applies separately, with uniform constants, to every set realizing the integer count and the local prescriptions.
