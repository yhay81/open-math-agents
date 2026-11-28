# A thin-shell transfer for the four-term two-arc mask

Let β=5/9, let B=(0,2/9)∪(4/9,7/9) in the circle, write e for the upper-arc indicator, and put F(x)=(2x−e(x))²−5e(x). For a circle step δ and four points xᵢ=x₀+iδ in B, put D=F(x₀)+F(x₃)−F(x₁)−F(x₂). The exact inequality

    D ≥ 4 dist(2δ,ℤ)²

holds, including the two steps 0 and 1/2, where D vanishes by periodicity. This permits a range of heights in the interval construction.

## Exact local check

Reverse the four terms to take 0<δ<1/2. For each sheet word e₀…e₃ and wrap word wᵢ=⌊x₀+iδ⌋, put (Lᵢ,Uᵢ)=B_{eᵢ}+wᵢ, where B₀ and B₁ are the two original open intervals. The admissible x₀ form the intersection of four open intervals (Lᵢ−iδ,Uᵢ−iδ). Pairwise comparison is equivalent to existence of a common point, hence exact projection to δ is obtained by intersecting

    (Lⱼ−Uᵢ)/(j−i) < δ < (Uⱼ−Lᵢ)/(j−i)

for 0≤i<j≤3. The choices are w₀=0, w₁,w₂∈{0,1}, and w₃∈{0,1,2}. The complete output of the companion Fraction script is

| e | w | step interval |
|---|---|---|
| 0000 | 0000 | (0,2/27) |
| 1111 | 0000 | (0,1/9) |
| 0101 | 0011 | (11/27,1/2) |
| 1010 | 0112 | (11/27,1/2) |
| 0110 | 0001 | (7/27,1/3) |

In the first two cases the four reals 2xᵢ−eᵢ form an ordinary progression of step 2δ. In the next two cases its step is 2δ−1. An ordinary progression of step z gives signed square difference 4z², proving equality in each of these cases. In the last case the signed difference of the constant offsets is +10. Each square is at most 25/81, giving D≥10−50/81>1. This establishes the displayed inequality for all steps.

## Transfer to integers

Condition independent uniform points of the circle to lie in B. The sum H=ΣF(Xᵢ) of d independent copies has variance at most a constant times d since F is bounded. Chebyshev puts at least half the conditional mass in an interval of length C√d. Dividing that interval into windows of width at most η, for 0<η≤√d, gives a shell S in Bᵈ of Haar measure σ≥cβᵈη/√d, where H lies in one common interval of width η.

Choose independent Haar θ,u in the d-torus and put A₀={n∈[N] : nθ+u∈S}. E|A₀|=Nσ. For a fixed four-term progression a+i h, h>0, the initial point aθ+u and the displacement hθ are independent Haar points. All four images lying in S forces the initial point to lie in S and

    4 Σ dist(2hθᵢ,ℤ)² ≤ H₀+H₃−H₁−H₂ ≤ 2η.

The coordinates of 2hθ in centered representatives are independent uniform in [−1/2,1/2). With λ=d/η the probability that their squared norm is at most η/2 is at most

    exp(λη/2) (∫_[−1/2,1/2] exp(−λx²) dx)ᵈ ≤ (πeη/d)^(d/2).

Take η=d N^(−2/d)/(16πe). At the dimension chosen below, η≤√d for all sufficiently large N. The bound on this ball is 4^(−d)/N. There are at most N² four-term progressions, so their expected count inside A₀ is at most 4^(−d)Nσ. For some θ,u, deleting one point per surviving progression leaves a four-free set of size at least (1−4^(−d))Nσ. Thus

    r₄(N) ≥ c N βᵈ √d N^(−2/d).

For N=2ʲ take d to be the nearest integer to (2j/log₂(9/5))^(1/2). The excess in d log₂(9/5)+2j/d due to rounding is O(j^(−1/2)). Therefore

    r₄(2ʲ) ≥ c 2ʲ j^(1/4) 2^(−2√(2log₂(9/5))√j).

The annular random-line and alteration method is due to [Green and Wolf](https://arxiv.org/abs/0810.0732). The four-term signed local inequality stems from the two-arc event construction. [O’Bryant’s general bound](https://arxiv.org/abs/0811.3057) does not give this coefficient, and the [2024 EHPS construction](https://arxiv.org/abs/2406.12290) controls three-term progressions. The [Elsholtz–Klahn–Lipnik finite-group construction](https://www.math.tugraz.at/~elsholtz/WWW/papers/elsholtz-klahn-lipnik-progression-free-sets.pdf) gives an asymptotic digit fraction 1/2 at k=4 under the congruence assumption, with constants and polynomial losses depending on the modulus. These comparisons do not certify priority over all other sources.
