# A finite certificate for growth at dilation 13/8

For every integer k ≥ 3, let R(n) be the largest size of a subset of {1,…,n} containing no arithmetic progression of length k and positive common difference. The files in this directory certify that, for **every integer n ≥ 0**,

    8595 R(n) ≤ 8594 R(⌊13n/8⌋) + 96.

Consequently the lower limit of R(⌊13n/8⌋)/R(n) is at least 8595/8594. Here R(n) tends to infinity, for example because powers of two form a set with no three-term progression.

## Reproduce

Run `python3 verify_rounding.py` in this directory using Python's standard library, with no optimization flags. The verifier reads three local data files. It checks all 39 rows, their integer weights, the lengths at all 786,432 residues, and 27 additional assignments. Its output gives the maximum uniform loss 96, the unique residue attaining that bound (155), the number of residues with zero loss (776,735), and a digest of the compressed witness.

## The mathematical inequalities

R is nondecreasing, R(0)=0 and R(n)≤n. Restricting a set to the first x sites and the last y sites gives R(x+y)≤R(x)+R(y). Removing at most h sites gives R(x+h)≤R(x)+h.

Also R(x)+R(y)≤R(max(0,x+y+max(x,y)−1)). For x≥y>0 place a maximizing x-interval at [1,x] and a maximizing y-interval at [2x,2x+y−1]. Any increasing progression crossing the two blocks has a step of size at least x between them. If it contains at least three points, it also has an adjacent pair in one block, where the step is at most x−1. This proves the assertion. An empty block follows from monotonicity.

## The 39 integer rows

Write D=786432 and U=1277952=13D/8. A row in `cert13_8.json` denotes a positive multiple of the inequality that the sum on the left dominates the sum on the right, up to an additive loss. Associate a nonnegative integer length qᵢ to every grid index i. For the rows below, (z)₊ means max(0,z).

| Row kind | Indices on left | Indices on right | Cost before multiplying by row weight |
| --- | --- | --- | --- |
| sub | a,b | c with c=a+b | (q꜀−qₐ−qᵦ)₊ |
| two | c with c≥a+b+max(a,b) | a,b | (qₐ+qᵦ+max(qₐ,qᵦ)−1−q꜀)₊ |
| mon | c≥a | a | (qₐ−q꜀)₊ |

These costs follow from the three elementary bounds above and the fact that R gains at most one per additional site. The certificate's weighted sum cancels every internal R(qᵢ), leaving 8594 R(qᵁ)−8595 R(qᴰ). Therefore the sum of weighted costs bounds 8595 R(qᴰ)−8594 R(qᵁ). In every assignment qᴰ=n and qᵁ=⌊13n/8⌋.

## From one residue to every integer

For r in {0,…,D−1}, the main witness supplies qᵢ(r). For n=r+tD use qᵢ(n)=qᵢ(r)+ti, where t is a nonnegative integer. This preserves both endpoint lengths. Each row cost is bounded by its cost at r. Sub row differences are invariant since c=a+b. Mon row differences can only fall since c≥a. For a two row, both 2qₐ+qᵦ−1−q꜀ and qₐ+2qᵦ−1−q꜀ can only fall, since 2a+b≤c and a+2b≤c. Taking their maximum and then its positive part therefore preserves the bound, even if the ordering of the two lengths changes.

In the 27 residues in `exceptions.json` a second assignment starts at r+D and extends by the same rule for t≥1. At n=r itself the additional bound 8595 R(r)−8594 R(⌊13r/8⌋)≤R(r)≤r follows from monotonicity. If the first and second assignments have losses C₀ and C₁, then max(min(r,C₀),min(C₀,C₁)) works for the entire exceptional residue. The verifier computes this quantity directly.

## Data format

`length_offsets.xz` decompresses to exactly 38D unsigned bytes. The 38 internal indices appear in increasing numerical order; within each index the bytes are ordered by r=0,…,D−1. A byte b encodes qᵢ(r)=⌊ir/D⌋+b−4. The verifier checks that all computed lengths are nonnegative. The two endpoint lengths are exact and require no stored bytes. The JSON exception arrays store ordinary signed decimal offsets from ⌊i(r+D)/D⌋ in the same increasing index order. The proof uses the stored values directly and requires no optimization software.

[Derivation of the 39 rows](README.md) · [Lean proof at exact multiples](../Doubling.lean)
