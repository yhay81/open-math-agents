# Seven and eight terms on 128 and 256 ordinary sites

Let r_k(N) be the largest number of points in {0,…,N−1} containing no k-term arithmetic progression of positive integer common difference. The self-contained exhaustive verifier and explicit witnesses give

| k | r_k(64) | r_k(128) | Number of maximizers at 128 | Bounds on r_k(256) |
|---|---:|---:|---:|---:|
| 7 | 50 | 98 | 5,120 | 190 |
| 8 | 51 | 99 | 4 | 192 to 196 |

For seven terms, the 190-point set comprises the integers below 256 whose two lowest base-seven digits are in {0,1,2,3,4,5}. For eight terms, the 192-point set has decimal bit mask `115169713879858871363378729750047566241899629623712836353119628646745475354607`, with the least significant bit representing 0. Both sets are checked directly.

## Replaying the calculation

Use GCC or Clang with the unsigned 128-bit integer extension and C++20 support. Each command runs on one core and prints the catalog sizes before the larger exclusions.

```sh
c++ -O3 -std=c++20 check.cpp -o check
./check 7
./check 8
```

No input data files, solver, or precomputed rank tables are needed.

## Why the search is exhaustive

The checker constructs the exact interval ranks through 64 in order. The rank increases by at most one upon appending a site. The test for an increase therefore only needs to search for a set one point larger than the preceding maximum. A partial set contributes its current size plus at most the rank of the unprocessed suffix. The same procedure enumerates every 64-point mask of the requested sizes.

To classify an ordinary interval of size 128, split it at 64. After reflection, the left cardinality can be chosen at least as large as the right. For seven terms and total 98, the unordered splits are 50+48 and 49+49. Only the second is possible. For total 97, the splits are 50+47 and 49+48. Only the second is possible. It gives 460,292 masks before including their reflections. For eight terms and total 99, the splits are 51+48 and 50+49. Exactly two masks realize the second split before reflection. The decimal masks, with 0 at the low end, are

```
318344869274097583060233471983290924927
338942672562976917386382997308844171199
```

For each 98-point or 99-point mask in the respective families, the checker directly tests every one-point extension for an internal progression. This proves maximality and therefore the exact 128-site ranks. Both eight-term representatives and their reflections contain 0 and 127. Removing one endpoint, and testing the full family, gives r_8(127)=98.

For fixed left-half membership, group every progression with right endpoint in the right half by its terminal site. A missing left predecessor already breaks the progression. If all left predecessors are selected, its right-half sites form a forbidden subset. A singleton forbids its site immediately. Several pairwise disjoint remaining forbidden subsets require distinct holes. For 64-site searches, the verifier also computes the maximum size of a legal subset of every 16-bit mask. It computes this by deleting one possible point of a contained progression and taking the maximum over those branches. The sum of the ranks of the four 16-site blocks is an upper bound for the right-side additions. When earlier sites enter the solution, any fully chosen predecessor set prohibits its terminal site. The incremental implementation processes this update when the final predecessor enters.

In the seven-term catalogue, all 5,120 maximizers omit exactly one residue modulo 7. The sorted fiber counts are 0,16,16,16,16,17,17. This gives a simple description of the entire family. Choose one of the five residues whose column has length 18 and omit it. In each of the four surviving length-18 columns, omit one of the four pairs (4,11), (5,12), (6,11), (6,13), with local zero-based coordinates. In each of the two length-19 columns, omit either (5,12) or (6,13). Every progression with difference coprime to 7 crosses the empty column, and each of the six columns hits every internal progression. Hence all 5 × 4⁴ × 2² = 5,120 choices work. At size 97 exactly eight members of the full oriented family meet all seven residues, and each has sorted fiber sizes 1,15,15,16,16,17,17.

For the seven-term 256-site upper bound, a 193-point set would have unordered half sizes 98+95 or 97+96. All 5,120 and 920,584 possible left masks respectively are tested and none admits the required right half. For eight terms, a 197-point set would require 99+98. In fact every 99-point left mask forbids even a 90-point right half. The verifier enumerates right sites in order using the same terminal-site constraints, disjoint-subset bounds, and suffix rank bounds. For suffixes longer than 64, the exact 128-site maximum and sums of proved bounds on two smaller intervals supply the rank bounds.

For comparison, the 64-site ranks also appear in [Karl Rubin's 1973 Table I](https://oeis.org/A003002/a003002.pdf).

An intermediate exhaustive check ruled out 192 points at length 256 for seven terms. [Source and replay](upper191/README.md)

The exact seven-term values are now r₇(256)=190, r₇(257)=191 and r₇(258)=192. The construction keeps the numbers whose lowest two base-seven digits both belong to 0,…,5. An exhaustive finite proof rules out 191 elements at 256, using independently derived half-interval ranks. [Proof, witnesses and standalone replay](exact190/README.md)

An eight-term-free set on 256 sites with at least 192 selected contains at most 98 of the sites of every 128-term progression. If a consecutive 128-site window contains 99, the total even falls to at most 186. [All translated windows](eight-window/README.md) · [The parity cases](eight-parity/README.md)
