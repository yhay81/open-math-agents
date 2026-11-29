# Finite refinements for five-term progressions in intervals

Write r₅(n) for the largest size of a subset of [1,n] without a five-term arithmetic progression of positive common difference. Each line below reports a complete exclusion. The target column is the tested cardinality.

| Interval length | Target | Proved upper bound | Endpoint width | Pieces | Fixed parity sets checked | Independent audit |
|---:|---:|---:|---:|---:|---:|---|
| 123 | 73 | 72 | 4 | 3,970 | 775,587,438 | [Coverage](coverage123.txt) |
| 126 | 75 | 74 | 4 | 2,029 | 192,466,041 | [Coverage](coverage126.txt) |
| 127 | 75 | 74 | 4 | 14,005 | 2,264,070,157 | [Coverage](coverage127.txt) |
| 128 | 75 | 74 | 2 | 6,298 | 1,851,190,431 | [Coverage](coverage128.txt) |

## Inputs and reductions

The prefix through 115 is certified by explicit upper searches and lower witnesses in the accompanying finite-prefix packet. The earlier upper bounds at 120, 124 and 127 come from separate exhaustive checks. The 120-site upper of 70 is attained. At each stage the verifier uses only entries for strictly smaller interval lengths. The 123-site result feeds the later stages, the 126-site result feeds the 127- and 128-site stages, and the 127-site result feeds the 128-site stage. Monotonicity and subadditivity propagate these caps to all shorter lengths. [Independent prefix through 115](../finite115/README.md) [Earlier finite upper certificates](../finite120_124/README.md) [Exact 120-site value](../exact120/README.md)

Every target here is odd, so a hypothetical set of that size has a unique denser parity. The verifier chooses the occupied positions at both ends up to the width given in the table and retains one orientation under reflection. Each remaining arithmetic window obeys its certified upper bound, which forces additional sites or holes when saturated. With the denser parity fixed, its two residue classes modulo four are enumerated and joined after checking the progressions spanning them. For each surviving primary set, the exact complementary search uses forbidden pairs, triples, quadruples and quintuples. A matching and proper colorings give upper bounds. Every surviving branch is examined and every putative solution is checked against all ordinary progressions in its original coordinates. [Mathematical description of the parity search](../finite115/README.md)

The Python audit independently regenerates the physical endpoint data and grouped parity constraints. Its C++ counter enumerates quarter subsets in decreasing coordinate order, selects the chosen physical sites and tests the projected forbidden edges when their last undecided vertex is considered. Its cardinality counts regenerate the source and partner classes for every split and every consecutive range of up to 1,024 source rows. The audit compares the entire resulting list with the transcript, including ranges whose dense-mask count is zero.

## Replay

Use C++20 with support for an unsigned 128-bit integer, and Python 3. The original run used one CPU. Run these commands from this directory.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
c++ -O3 -std=c++20 quarters.cpp -o quarters
c++ -O3 -std=c++20 positive.cpp -o positive
./positive 126 73 < witness126.txt
```

Then use the following commands for each row, in the order shown. Set n to the interval length, t to its target and w to the endpoint width.

```sh
WIDTH="$w" ./verify "$n" "$t" --pieces-from 0 > new-run.txt
python3 check_plan.py "$n" --width "$w" --transcript new-run.txt
python3 check_plan.py "$n" --width "$w" --transcript "run$n.txt"
```

The file `witness126.txt` is a 73-point set in [1,126]. It checks the positive path for each choice of the fixed parity. In each transcript a final zero counts a range where the two quarter lists had no joined primary set. The range itself was still covered.
