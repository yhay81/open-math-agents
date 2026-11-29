# Ordinary eight-term progression ranks at 135 and 256

The maximum size of an eight-term progression-free set on 135 sites is **104**. On 256 sites the verified bounds are **192 to 195**. Sites are numbered from zero, and every positive integer common difference is tested.

The inputs from the companion packets are the [four maximum 99-point masks at 128](../../ordinary-eight/README.md) and the [exclusion of a 196-point set with an empty residue modulo seven in a half](../eight-negative/README.md). The [disjoint packings](../eight196/README.md) show that a half of size 99 permits at most 95 points opposite. Hence a 196-point set on 256 sites would have two 98-point halves, each meeting all seven residues.

At 135, appending any subset of the seven final sites to any of the four 99-point masks gives at most 102 points. A hypothetical 105-point set must therefore fill its last seven sites and have a 98-point left window. Reflection forces the first seven sites too. In particular the 98-point window meets every residue. Its seven-site extension can be tested directly.

## Reproduction

Run `python3 check.py --quick` for both explicit lower bounds and the four 99-point extension tests. Run `python3 check.py` to rebuild and check every positive 98-point half. A C++20 compiler with unsigned 128-bit integers suffices. The program runs single-threaded and normally takes one to two hours. Use `--work PATH` to retain the generated catalogues and logs. Rebuild the two companion inputs independently by their instructions.

| Left quarter size or high eight bits | Stored 98-point masks | Orientations tested | Orientations containing the initial seven | 256-extension search nodes |
|---|---:|---:|---:|---:|
| 51 | 36 | 72 | 62 | 15 |
| 50 | 37,997 | 75,994 | 32,387 | 3,585,090 |
| 49, prefix 0–63 | 332 | 664 | 268 | 2,847 |
| 49, prefix 64–127 | 3,076,119 | 6,152,238 | 3,650,080 | 244,508,336 |
| 49, prefix 128–191 | 693,263 | 1,386,526 | 15,755 | 199,340,093 |
| 49, prefix 192–255 | 19,357 | 38,714 | 17,353 | 3,565,467 |

All extension tests failed. The table counts tested orientations with multiplicities arising from reflection. The 104-point lower-bound mask is `21692331044029256060700829928278498197375`. The 192-point lower-bound mask is `115169713879858871363378729750047566241899629623712836353119628646745475354607`.

## Completeness

By reflecting the 128-site interval in its midpoint, a 98-point mask has quarter sizes 51+47, 50+48 or 49+49. The first two rows enumerate the heavier quarter fully, using the exact ranks through 64 computed from scratch. For the tied pair, write the two unsigned 64-bit words as F,G from left to right. One orientation satisfies F ≤ reverse(G). The first two prefix ranges enumerate all G and may duplicate a reflection. The last two ranges require this inequality. In a recursion with possible right sites V the largest possible reverse(G) is reverse(V). If this is below F the branch fails. Put t=bit_length(reverse(V)−F). Every set bit of reverse(V) in positions t or higher must be kept, since deleting such a bit alone produces a word below F. When F has its four largest bits set, canonicality forces G to have its four smallest bits set, giving eight consecutive selected positions across the midpoint. This justifies the final sixteen skipped prefixes. In all six rows **both orientations** of every emitted representative are tested separately at 135 and 256.

The 49-point left recursion scans sites downward. Its inclusion branch prohibits the smallest site of an eight-term progression when its other seven sites have been chosen. Its cardinal upper bound sums the exact attainable sizes on four disjoint 16-site portions of the remaining mask. Exact submask ranks on 16 sites follow by branching on a hole of any currently contained progression. The initial 64-site prefix ranks are generated without a table.

After fixing the left word, instantiate every progression reaching the right half, including progressions wholly on the right. Discard any progression already broken on the left and demand a hole among its remaining right sites. Singletons force holes. Any larger residual containing a known two-site residual is redundant. Pairwise disjoint residuals require distinct holes. The recursion tries every possible first hole in a remaining obligation, marking all preceding candidates as included. To generate positive 98-point windows, a residue empty on the fixed left must be represented on the right. During completion from 128 to 256, each fixed left window already meets all residues so the right extension is searched unrestricted. The 135-site test independently scans every progression reaching the forced seven-site tail.
