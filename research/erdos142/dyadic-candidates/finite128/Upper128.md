# A finite upper bound for five-term-progression-free subsets of [1,128]

A subsequent [complete 77-point exclusion](upper76/README.md) improves the upper bound to 76.

Every subset of `{1,…,128}` containing 78 points contains a five-term arithmetic progression of positive common difference. Thus **r₅(128) ≤ 77**. The preceding upper bound 78 follows by partitioning [1,128] into intervals of lengths 13 and 115. The sole external numerical premise after running the included small-rank verifier is the published bound r₅(115)≤67. Only hull lengths up to 51 occur. An independent checker proves every small upper bound used, including r₅(13)≤11. [OEIS A003004](https://oeis.org/A003004) · [Numerical data](https://oeis.org/A003004/b003004.txt)

## Endpoint reduction

It suffices to rule out a set of exactly 78 points because progression avoidance is preserved under taking subsets. Its first and last 13 sites must each contain 11 points, since the remaining 115 sites contain at most 67. Enumerating the two holes in an interval of length 13 gives precisely the pairs (4,9) and (5,10) in inward-reading coordinates. Reflection interchanges the ends. If both inward-reading pairs are (4,9), at most ten sites outside [5,119] can be occupied. This leaves two orientations up to reflection. Whenever four of the five entries in a progression are fixed present, the fifth is fixed absent.

## Enumerating one parity

At least one of odd or even positions contains 39 points. For each of the two endpoint cases, the program treats each parity in turn as the primary side. Dividing the step by two identifies that parity with a 64-site interval. A progression consisting entirely of fixed positives and variable primary positions forbids the simultaneous presence of those variable positions. The program enumerates primary sets satisfying all these forbidden-subset constraints.

The enumeration assigns free sites alternately from the ends of the remaining interval. For a forbidden subset of size at least two, choosing its next-to-last site in this order forces its last site absent if every earlier site in the subset was chosen. A forbidden singleton is absent from the start. Two upper bounds prune branches that cannot reach 39. First, the tabulated extremal bound on the interval spanning the remaining sites is reduced by the number of fixed positives in that interval. Second, the remaining allowed sites are intersected with four disjoint blocks of 16, and the exact rank of each allowed mask in its block is summed. These small ranks are computed internally. If a mask contains a progression, every legal submask omits at least one of its five sites, giving the recursive rank calculation.

## Bounding the opposite parity

Let the enumerated primary set contain q points. The opposite parity must contribute at least 78−q. For each five-term progression whose primary entries have all been chosen and whose opposite entries avoid fixed holes, discard any of its opposite entries already fixed present. A single surviving entry is forced absent. Two surviving entries cannot be present together. Larger surviving sets can be ignored.

After removing forced holes, the program tests the available number of sites and the four-block upper bound on them. It also builds a graph on the remaining opposite sites, retaining forbidden pairs whose indices in the 64-site interval have opposite parity. Each edge requires the omission of at least one endpoint. A matching of size h thus gives the upper bound (number of available sites)−h. The program tries a greedy matching, then uses augmenting paths in this bipartite graph. Every enumerated primary set fails at least one of the upper-bound tests.

| Inward holes, left and right | Primary side | 39 | 40 | 41 | 42 | 43 | 44 | Unresolved |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| (5,10), (5,10) | Odd | 281,113 | 15,187 | 540 | 10 | 0 | 0 | 0 |
| (5,10), (5,10) | Even | 281,113 | 15,187 | 540 | 10 | 0 | 0 | 0 |
| (5,10), (4,9) | Odd | 2,862,261 | 318,090 | 25,391 | 1,296 | 32 | 0 | 0 |
| (5,10), (4,9) | Even | 13,540,195 | 1,804,139 | 186,295 | 13,914 | 672 | 16 | 0 |

The four searches examined 19,346,001 primary sets covering every possible 78-point set. A candidate with 39 points in each parity is covered in both primary-side searches. No primary set had more than 44 points.

## Replay

The standard-library C++20 verifier runs on one CPU and uses 128-bit integers supported by Clang and GCC.

```sh
c++ -O3 -std=c++20 small.cpp -o verify_small
./verify_small
c++ -O3 -std=c++20 verify_upper128.cpp -o verify_upper128
./verify_upper128
c++ -O3 -std=c++20 positive_control.cpp -o positive_control
./positive_control
```

The main verifier must report zero unresolved primary sets in all four branches and exit successfully. The separate positive control constructs 400 legal sets consistent with the two endpoint cases. It checks directly for progressions by bit shifts, then verifies that every set survives both the primary enumeration path and the complementary-parity estimates at its actual sizes.

The upper-bound verifier has SHA-256 `ca8c2ff01e6edb092372cd11d7261cd37cbe091af03896bf3daf4c32513db1ef`. The sole external rank premise is r₅(115)≤67 after the independent small-rank replay. [Endpoint replay](endpoints.py) · [Small-rank proof](small.cpp) It gives one upper bound at the dyadic scale 2⁷. The exact extremal value and the asymptotic question remain open.

## Separate certificate for the affine-window relaxation

The two rational vectors embedded in `verify_window_barrier.py` supply a denominator-60 feasible point of total mass 78 in each of the two surviving endpoint orientations. Running `python3 verify_window_barrier.py /path/to/b003004.txt` against the cited b-file checks all 36,985 affine windows of lengths 1 through 115 with integer arithmetic. Thus arbitrary nonnegative real combinations of these window inequalities and pointwise bounds, even after fixing the listed endpoint bits, have optimum exactly 78.

The 73-point witness at N=127 in the event note #190133 also supplies a lower bound at 128. Here position x is represented by bit x of the decimal mask. Its cardinality and every common difference can be checked by the small direct script below. [Witness replay](check_witness.py) · [Official record](https://lefttosolve.com/api/desk/board?problem=Erdos142.erdos_142.variants.isTheta&since=190132)

At the lower endpoint, an independent complete enumeration of residue patterns shows that a 74-point five-free set would need at least five points in every residue class modulo five. This also forces at least eight per class at size 77. [Proof, positive control and replay](mod5/README.md)
