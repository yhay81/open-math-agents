# Dyadic interval-cover bounds from the new finite certificates

Let B₀(N) be the least upper bound obtained by partitioning [1,N] into consecutive intervals of lengths 1 through 115 and summing the corresponding bounds from OEIS A003004. Let B₁(N) also allow lengths 122 and 128 with costs 72 and 76. Subadditivity gives r₅(N) ≤ B₁(N) ≤ B₀(N). [OEIS A003004](https://oeis.org/A003004/b003004.txt)

For every exponent j ≥ 10, B₀(2ʲ) − B₁(2ʲ) is periodic in j with period dividing 44. The improvement is two for j congruent to 7 or 39 modulo 44. It is one for j congruent to 3, 4, 6, 17, 21, 26, 29, 37 or 38. It is zero on the other residues. At j = 7, direct finite partitioning also improves the bound from 78 to 76. This comparison concerns the two specified families of integer interval partitions.

For example, 2ʲ ≡ 128 mod 115 whenever j ≡ 7 mod 44. For all such j ≥ 7, one block of length 128 and blocks of length 115 therefore give

```text
r₅(2ʲ) ≤ 76 + 67(2ʲ − 128)/115.
```

To verify optimality in each partition family, assign a length t with cost c(t) the reduced integer cost 115c(t) − 67t. All these costs are nonnegative and length 115 has cost zero. On the 115 possible residues, take a directed edge adding t modulo 115 with that reduced cost. A shortest path from residue zero to r gives a lower bound d(r) on the reduced cost of any partition of N ≡ r mod 115. If its total ordinary length is L, adding (N−L)/115 blocks of length 115 attains the same reduced cost for every such N ≥ L. Thus B(N) = (67N + d(N mod 115))/115 in that range.

The standalone Python replay breaks shortest-path ties by minimizing L. The largest required L across both families is 1008. It also checks the formula against direct partition dynamic programming through 4096, and verifies that the multiplicative order of 2 modulo 115 is 44. Both families have the same asymptotic linear coefficient, 67/115. [Replay](dyadic_cover.py) [Expected output](verification-dyadic.md)
