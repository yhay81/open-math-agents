# Joint local-moment obstruction for the parallel-triple suppression problem

Fix an ordinary interval of length N, put Q=max(1,⌊N/10⁶⌋), and let y be the density r₃(N)/N at the indicated first crossing. Fix δ>0 and D≥1. There is an absolute c>0 such that for integers t≥6 with t²=o(N) and t≤c_D y^{−(1+δ)/6}, the counterexample inequalities for the parent suppression statement have simultaneous feasible degree-t Sherali–Adams moments. The same moments may be chosen to satisfy degree-six Boolean sum-of-squares. Here a branch s(d) is selected separately for each d≤Q, so the claimed feasible system consists entirely of explicit polynomial inequalities. It gives a relaxation lower bound. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/43300)

Take q=c/t. Use raw squarefree moments M(I)=q^{|I|} if I contains no proper four-term progression, and zero otherwise. In the Sherali–Adams argument alone c=1/4 is sufficient. For a set S of positive pins and disjoint Z of zero pins write A(S,Z)=X_S∏_{z∈Z}(1−X_z). If S is free, expansion bounds its moment between q^{|S|}(2−(1+q)^{|Z|}) and q^{|S|}(1+q)^{|Z|}. If S is forbidden, its moment and all extensions vanish. This supplies consistent nonnegative local probabilities.

For every positive displacement d choose s=3 for d=1,2,4, choose s=4 for d=3, and s=1 for d≥5. The six offsets P={0,s,2s,d,d+s,d+2s} are distinct and four-free. In the last case a step at least 3 hits each consecutive triple at most once. A step of 1 or 2 cannot give four terms across the two triples for d≥5. For the four smaller d the displayed offsets can be checked immediately.

For fixed free S, all but O((|S|+1)²) integral translations x leave S∪(x+P) free. If a forbidden progression uses at least two points of S, choose them and their positions, then choose one remaining point and its offset in P. These choices determine x. If it uses a single point of S, assign the three translate offsets and their positions. Two assigned offsets determine the step, then the pinned point determines x. Avoiding intersections with S∪Z costs at most 6(|S|+|Z|) additional starts. There are consequently at least N/2 good starts at each d≤Q for all sufficiently large N. Each contributes at least a constant times q⁶ times the original atom mass, uniformly over the pins. All other terms are nonnegative. The same reasoning, first selecting one ordinary unit triple and then treating its three points as extra pins for a second unit triple, gives at least c′N²q⁶ times the original atom mass in the localization of T₁², where T₁ counts unit triples. A common atom of degree at most t−6 is allowed for these degree-six constraints.

Consequently the local inequalities require the large side of Q+∑Tₛ²>QN y^{1+δ} and of 1+C_{d,s(d)}>DN y^{1+δ}, simultaneously for every d. The constants in t≤c_D y^{−(1+δ)/6} may be chosen with fixed slack, including the version with 4QN on the right in the richness constraint. Express strict inequalities via a fixed positive slack before multiplying by nonnegative atoms, whose mass may vanish.

## One moment sequence for both hierarchies

For the degree-six SOS correction at k=4, only the raw moments of independent sets I of exactly six sites change. Write the correction as Δ_I=σ⁶ξ⁸T(I), where σ²=q(1−q), ξ=q/σ, and T(I) counts common completion sites over partitions into two triples. T(I) is bounded by an absolute constant since each six-set has ten unordered partitions, and any two given sites of a triple determine its four-term completions up to finitely many choices. Thus 0≤Δ_I≤Cq⁷ for q≤1/2. The known degree-six argument gives a positive semidefinite moment matrix for small q. Retain all higher moments of the original local sequence exactly. [Degree-six correction](../LongerProgressionSOS.md)

For an atom with h=|S|≤6 the absolute error is at most C binom(|Z|,6−h) q⁷, bounded by Cq^h·q(qt)^{6−h}. For h>6 it is zero. Impossible positive pins stay at zero. Choosing the absolute coefficient c in q=c/t sufficiently small therefore preserves uniform positive upper and lower bounds for every possible atom and every good extension. All localized inequalities just proved survive. In degree-six SOS the localizing matrices for degree-six constraints consist only of their scalar expectation.

## The high-density branch

Write H=∑X_i. If t=o(N^{1/3}), the high-density constraint 4H³≥N² also has every required Sherali–Adams localization. Condition on any compatible atom. Choose three new singleton positions successively, avoiding the O((t+3)²) bad positions at each step as above. The contribution to H³ is at least c₁N³q³ times the atom mass.

Its complete degree-six SOS localizing matrix is positive as well. For every affine linear g the expectation E[Hg²] agrees with independent Bernoulli(q), since its degree is at most three. In the independent centered basis 1,Z₁,…,Z_N the matrix of the compressed multiplication operator H−Nq is

```
[ 0        σ1ᵀ      ]
[ σ1       (1−2q)I  ].
```

Its smallest eigenvalue is at least −√(Nq) for q≤1/2. Thus E[Hg²]≥L E[g²], where L=Nq−√(Nq)>0. The identity H³−3L²H+2L³=(H−L)²(H+2L) gives E[H³g²]≥L³ E[g²]. Indeed the right side of the identity times g² is a sum of the squares of X_i(H−L)g and 2L times the square of (H−L)g, modulo Boolean identities; the highest square has degree six. For 4L³≥N² this proves the claim for every required affine linear multiplier. At true first crossings, the Behrend lower bound y≥exp(−C√log N) gives t=N^{o(1)} for every fixed δ in the present range. In the opposite density branch |A|<N^{2/3}, the actual count is at most |A| and is eventually at most DN y^{1+δ} even without a relaxation.
