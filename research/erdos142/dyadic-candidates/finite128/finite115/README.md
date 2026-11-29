# Independent checks of the five-term extremal sequence

Write r₅(n) for the largest cardinality of a subset of [1,n] with no five distinct terms in arithmetic progression. The completed upper certificates in this directory prove the tabulated entries through 115 from scratch, including **r₅(115)=67**. A further 68-point set at 116, together with the 115-site upper plus one, proves **r₅(116)=68**. Cariboni's witness file attributes the values for lengths 6–74 to Wagstaff, 75–110 to Shao, Deng, Liang and Xu, and 111–115 to Cariboni. The accompanying files recheck the values and give credit to their earlier computation. [Wagstaff](https://doi.org/10.1090/S0025-5718-1972-0325500-5) [Shao, Deng, Liang and Xu](https://www.sciencedirect.com/science/article/pii/S0022000011001024) [Cariboni's witnesses](https://oeis.org/A003004/a003004.txt)

## Progression-free sets attaining the proposed values

Each row of `witnesses.hex` gives the interval length, cardinality and a hexadecimal integer. Bit i stands for position i+1. The Python checker verifies cardinality, range and every possible initial point and positive difference. The one-line witness at length 116 uses positions starting from 1. Its upper bound follows from r₅(115)≤67 by removing the final position. The completely replayed upper computation below proves this last premise. [Witness data](witnesses.hex) [116-site witness](witness116.txt)

```sh
python3 check_witnesses.py
```

## Upper certificates

First prove the proposed upper entries through 101 in increasing order. When the preceding entry plus one suffices, mark that entry proved. Otherwise a counterexample of the next larger size must contain both endpoints. The search decides one position at a time and forbids the future last point of any progression whose first four points have been chosen. Caps for the remaining shorter interval and small exact subset ranks give necessary upper bounds. At 104 the second, independent search chooses the denser parity and checks all complementary possibilities. The 104-site cap extends to 102 and 103 by monotonicity. [Prefix transcript](prefix101.txt) [104-site transcript](verify104.txt)

```sh
c++ -O3 -std=c++20 prefix.cpp -o prefix
./prefix 101 < proposed.txt
c++ -O3 -std=c++20 verify104.cpp -o verify104
./verify104 104 65
```

Now prove the upper at 108, then the upper at 112. Each program selects inward-reading endpoint patterns, propagates necessary inequalities on arithmetic windows and assigns a denser parity to enumerate. The previous upper through 101 and the completed anchor bounds at smaller lengths are the only numerical inputs used by these searches. Every larger cap needed inside an intermediate interval follows by monotonicity or subdivision. Inside each parity, the program generates its two classes modulo 4, joins them and checks the available sites in the other parity. On the complementary side forbidden pairs, disjoint forbidden sets and greedy clique coloring give upper bounds. A final exhaustive recursion enforces all remaining forbidden sets, including those of sizes three through five. Candidates reaching the specified target are checked directly in the original coordinates. [Search principle](../finite120_124/README.md)

| Interval length | Cardinality excluded | Endpoint/parity cases | Shared groups | Dense candidates after the preliminary filters |
|---|---:|---:|---:|---:|
| 104 | 65 | One orientation by reflection | One parity join | 402,152 |
| 108 | 66 | 97 | 20 | 18,285,599 |
| 112 | 67 | 97 | 20 | 73,416,629 |

```sh
c++ -O3 -std=c++20 chain.cpp -o chain
./chain 108 66 > run108.txt
python3 check_coverage.py chain 108 66 run108.txt
./chain 112 67 > run112.txt
python3 check_coverage.py chain 112 67 run112.txt
```

The coverage checker regenerates the complete endpoint/parity list, compares it with the run, and counts shared denser-parity searches once. It also accepts the supplied text transcripts. The caps r₅(108)≤65 and r₅(112)≤66 fill the intervening entries by monotonicity. Subdividing 113 into 112 and one gives r₅(113)≤67. [108-site result](coverage108.txt) [112-site result](coverage112.txt)

## Complete 115-site check

At length 115 the code uses precisely the preceding upper certificates, including r₅(112)≤66. The 114-site cap actually used is ≤68 from 112 plus two. The program recomputes the endpoint lists for the target size 68. For a tied parity split (34,34) it assigns the pair to one side. Larger parity classes have their usual unique majority. This gives 16 distinct endpoint/parity cases in nine groups. The additional bounds on the complementary parity use AP-free masks on its five residue classes, two end intervals of length 15 and disjoint translates and dilates of a 20-site interval. A legal completion must meet each bound. Its final clique recursion continues until all possibilities are exhausted or a witness is found.

```sh
c++ -O3 -std=c++20 verify115.cpp -o verify115
./verify115 115 68 > run115.txt
python3 check_coverage.py verify115 115 68 run115.txt
c++ -O3 -std=c++20 positive115.cpp -o positive115
./positive115 < witness115.txt
```

The completed positive control recovers an explicit 67-point witness with either choice of the fixed parity. The 115-site exclusion covered all 16 endpoint/parity cases in nine groups and checked **1,616,878,021** denser-parity masks. The original single-core checkpoint intervals total 126.0 minutes of wall time, including pauses. It establishes the upper also for 114 by monotonicity and for 116 by adding one. [115-site run](verification115.txt) [Coverage](coverage115.txt) [Positive-control output](positive115.txt)


## Independent structural verification

The additional Python program independently reconstructs all 128-bit endpoint masks, choosing the accepted inward-reading patterns and propagating arithmetic-window inequalities. It independently projects the fixed and missing points to each primary parity, enumerates its surviving mixed constraints and regenerates the sort order of the group keys. It compares every logged branch with its individual expected group and verifies that every embedded short cap agrees with the separate prefix certificate.

```sh
python3 check_structure.py chain 108 verification108.txt
python3 check_structure.py chain 112 verification112.txt
python3 check_structure.py verify115 115 verification115.txt
```

The 108- and 112-site computations each have 53 physical endpoint pairs. The 115-site computation has eight. [108-site structural comparison](structure108.txt) [112-site comparison](structure112.txt) [115-site comparison](structure115.txt) [Checksums](SHA256SUMS)


## Replaying the optimized complementary search

The original split run used `verify115.cpp` for groups 0 through 1 and `verify115opt.cpp` for groups 2 through 8. Both generate the same denser-parity masks and the same nine group labels. Either verifier can replay the entire run. To reproduce the original split, use `--group j` after `115 68` with the indicated source. The search may also start at a specified group with `--from j`.

For each fixed primary parity, the optimized source enumerates the compatible five-term progressions in bits. A mixed progression uses two or three sites of the opposite parity. A pure progression there uses five. Globally required sites are removed from those rows to obtain the current forbidden subsets. The independent ordinary-coordinate checker compares the entire multiset of residual rows on 6,000 partial boards, including empty rows.

A maximum matching in the forbidden bipartite graph gives a second proper partition for a compatible clique. Every matched pair is one class and every unmatched site forms a singleton. Upon restriction to the remaining vertices, a surviving singleton is compulsory when the number of nonempty classes equals the cardinality still required. The same conclusion holds for each singleton of a tight greedy coloring. The program enforces their union, rejects incompatible mandatory points and then shortens affected forbidden sets. Exhaustive comparison on 1,500 independent random finite hypergraphs checks both the exact maximum and the exclusion of the next cardinality. The actual 67-point control is recovered in both parity orientations.

```sh
c++ -O3 -std=c++20 verify115opt.cpp -o verify115opt
./verify115opt 115 68 > optimized-run.txt
python3 check_coverage.py verify115opt 115 68 optimized-run.txt
python3 check_structure.py verify115opt 115 optimized-run.txt
c++ -O3 -std=c++20 check_active_rows.cpp -o check_active_rows
./check_active_rows
c++ -O3 -std=c++20 check_matching.cpp -o check_matching
./check_matching
c++ -O3 -std=c++20 positive115opt.cpp -o positive115opt
./positive115opt < witness115.txt
```

[Active-row test](active_rows_check.txt) [Matching test](matching_check.txt) [Positive control](positive115opt.txt)


## Using the certified prefix

The value at length 115 supplies the numerical premise of the separate certificates for lengths 120, 124, 127 and 128. In order, they prove r₅(120) ≤ 70, r₅(124) ≤ 73, r₅(127) ≤ 75 and r₅(128) ≤ 75. The full prefix also supplies the short ranks in the dyadic calculation. All finite rank inputs in this chain now have an included upper computation and an explicit lower witness wherever equality is asserted. [Finite prerequisites](../finite120_124/README.md) [128-site upper](../upper75/README.md) [Dyadic proof using the 128-site bound](../boundary75/README.md)
