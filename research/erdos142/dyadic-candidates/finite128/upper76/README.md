# Excluding a five-term-progression-free set of 77 points in [1,128]

Every set of 77 integers in [1,128] contains a five-term arithmetic progression with positive common difference. Equivalently, **r₅(128) ≤ 76**. Its only external numerical premise is r₅(115)≤67. The verifier derives each short-interval bound it uses from the forbidden progressions. [OEIS A003004 data at 115](https://oeis.org/A003004/b003004.txt)

## Endpoint cases

A set of 77 points must occupy at least 10 of the first 13 sites, since the remaining 115 sites contain at most 67 points. The same holds at the right endpoint. A direct check of the 8,192 binary masks of length 13 leaves 34 admissible patterns. Up to reflection there are 595 pairs. For each arithmetic window W of length ℓ≤51 or ℓ=115 use its upper bound h. If the known present sites in W already total h, every other site of W is absent. If the available sites outside W total 77−h, all must be present. A contradiction discards the branch. Iterating these implications leaves 264 endpoint pairs.

When the two inward-reading patterns are equal, reflection interchanges the two parities. Other pairs require both parity choices. This gives 510 endpoint/parity branches.

## Checking the short interval bounds

The verifier proves a table of upper bounds for lengths 1 through 51 by strong induction. Adding one site raises the maximum by at most one. At a plateau, suppose a set one point larger than the proposed upper exists. Its endpoints must be present, since deleting either would otherwise leave a set larger than the verified upper on the previous length. A binary recursion checks all interior choices. It rejects a branch when an occupied five-term progression appears, a completed suffix exceeds its already verified bound, or the remaining suffix cannot supply the required count. This includes the bound of 22 on 32 sites.

## Splitting the dense parity into two classes modulo four

One parity has at least 39 points. Its two classes modulo four consist of 32 sites each and contain at most 22 points each. Therefore both must have between 17 and 22 points. The verifier lists every possible subset in each class at each such cardinality, respecting the fixed sites and every five-term progression whose other sites are fixed present.

For each pair of cardinalities with sum q≥39, combine a mask from each class. For a progression involving unfixed sites in both classes and no other unfixed sites, write its required masks as L and R. A mask A covering L cannot be paired with a mask B covering R. If a progression meets a fixed absent position it imposes no condition. The implementation filters 64 partner masks with one machine word. This enumerates every feasible dense parity mask.

## The complementary parity

The complementary parity must contain at least 77−q points. A progression with all dense-parity entries present forbids taking its remaining complementary entries simultaneously. Remove fixed positives from this remaining subset and skip progressions meeting a fixed hole.

* A singleton forces a missing point. A disjoint family of forbidden pairs forces one additional missing point per pair. The verifier uses a greedy pairing and, when needed, an augmenting-path matching on a bipartite subgraph.
* Four disjoint blocks of 16 give another upper bound for an available complementary mask. The exact rank of every 16-bit pattern is computed internally by choosing any contained progression and trying the deletion of each of its five sites.
* If these bounds permit 77 points, the verifier considers every intact forbidden subset, including triples and five-tuples. It chooses one such subset and branches on deleting each possible member. A greedy family of disjoint intact subsets gives an additional pruning bound. A leaf with no intact forbidden subset gives a witness, which is tested directly against all the five-term progressions of [1,128].

One preliminary bound computes some forced singletons and disjoint pairs in parallel. Write P for the dense 64-bit mask, p=0 for odd positions in one-based coordinates and p=1 for even positions. In zero-based board coordinates, the dense sites have the form 2a+p. For odd step d=2h+1, the three dense sites in a five-term progression with dense endpoints have compressed indices a,a+d,a+2d. The intervening two complementary sites have indices b=a+h+p and b+d. In the other orientation the complementary triple has indices b,b+d,b+2d and the two dense sites begin at b+h+1−p. These two identities give the bitwise forbidden pairs and forced singletons in the source. Every deduction is one of the ordinary five-term constraints.

## Replay

Build the single source file with GCC or Clang and C++20. It uses 128-bit integers.

```sh
c++ -O3 -std=c++20 verify76.cpp -o verify76
./verify76
```

The source regenerates all 264 endpoint cases. Run `./verify76 --cases` to print them. A single branch can be checked as `./verify76 0:0 0`, where the first argument contains the two endpoint pattern indices and the last argument chooses the dense parity. The no-argument run checks all 510 branches and fails if it finds a valid witness.

## Recorded exhaustive run

All 510 branches completed with zero unresolved sets. The program checked 863,832,282 dense parity masks in their respective endpoint branches. The preliminary exclusions left 834 complementary instances requiring exact branching, which used 102,118 search nodes. The complete replay on one ARM64 CPU took 661.24 seconds of wall time, 630.94 seconds of user CPU, and 5.16 seconds of system CPU. Maximum resident memory was 261,914,624 bytes. The recorded run began at endpoint index 97 and wrapped around using `./verify76 --rotate 97`. The no-argument run checks precisely the same branches in lexicographic order. [Full branch transcript](verification.txt)

The SHA-256 of the verifier source is `ea268441566a299e97c936306500d18c8b80b729ac336ecfbc9c886ac427f788`. The transcript has SHA-256 `b5987e79451c5ebd2122b735107e91a74829a78eaab1780daca2430889b160a7`.

## Positive control

The replay can also test the 73-point witness given in event note 190133. The direct bit-mask test checks all five-term progressions first. In both primary parities, the control confirms that each component lies in its class-pattern list, that the mixed constraints permit their combination, and that the complementary search retains the actual set of the required size.

```sh
c++ -O3 -std=c++20 positive76.cpp -o positive76
./positive76
```

The control confirmed splits of 36+37 and 37+36 in the two parity orders. [Positive control output](control.txt)

The public 73-point witness is contained in [1,127]. In particular the current bracket from these two certificates is 73 ≤ r₅(128) ≤ 76. This is a finite bound at one dyadic scale. The asymptotic order remains open.
