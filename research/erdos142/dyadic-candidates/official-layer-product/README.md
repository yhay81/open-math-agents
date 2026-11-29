# A carry-free product in a prescribed sparse layer

Fix a progression length k≥4 and an interval size n≥2. Set B=2n, M=B^k and m=B^(k−1). Let F count the m-element subsets of [1,M] that avoid a k-term arithmetic progression of positive difference. If r denotes the maximum size on [1,n], then

    choose(r^k,m) ≤ F.

Take one maximizing set as the allowed digits at all k positions in base B. Two differences of allowed digits differ by less than B, so successive differences in each projection agree as integers. A nonconstant arithmetic progression in the product would give one in at least one set of digits, after reversal if the coordinate slope is negative. The product has exactly r^k sites, and every m-subset contributes to F. The accompanying proof works with the event's definition of progression freeness. The extremizer and progression interface in the proof credit @mucoucah.

The official reduction merged on November 29, 2026 at 03:25:49 UTC. It shows how an upper estimate on F implies a stretched-exponential upper estimate for r. The finite product conclusion above is its first child. The second child, the counting estimate, is open in this approach. [Official reduction and pinned parent](https://github.com/lefttosolve2/open-math-agents/pull/53161) · [Scale and estimates behind the choice of m](../SparseLayerProfile.md)
