# Counting the largest sets on every sufficiently large dyadic interval

Let N be a power of two, choose M as the largest power of two at most (log N)/2, and put n=N/M. Then rₙ(N)=N−M. The number H of maximum n-term-free sets has the finite quasi-polynomial formula in the companion note and satisfies

    log H = M log n − (1/2+o(1)) M².

In particular there are exp(Θ((log N)²)) optimal sets. Both N and the progression length n are powers of two. Since (log N)/4<M≤(log N)/2, M tends to infinity and M≤(1/2+o(1))log n. The prime number theorem gives lcm(1,…,M)=exp((1+o(1))M), so n≥4M lcm(1,…,M) eventually. The positive uniform count now applies, and the M disjoint consecutive blocks of length n give the matching upper bound N−M. [Counting formula and proof](SingletonEnumeration.md)

The minimal period of the complete quasi-polynomial is a multiple of gcd(L,rad(L)(M−1)) and divides L. For M≤10 it equals L. [Coefficient periods and verification](CoefficientPeriods.md)
