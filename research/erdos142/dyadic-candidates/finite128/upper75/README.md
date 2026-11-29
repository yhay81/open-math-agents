# A finite upper bound for five-term progression-free sets at 128

Every 76-point subset of [1,128] contains a five-term arithmetic progression with positive difference. A direct 73-point witness gives **73 ≤ r₅(128) ≤ 75**.

The numerical premise is r₅(115)≤67. First run the three preceding local computations to obtain r₅(120)≤70, r₅(124)≤73 and r₅(127)≤75, in that order. The 128-site program independently generates its short-interval upper bounds through 51. It uses no other published rank or occupancy restriction. [Earlier local computations](../aux120-127/README.md) [Cariboni’s table at 115](https://oeis.org/A003004/b003004.txt)

## The search

Since removing either endpoint would leave 76 points in an interval of length 127, both endpoints are forced. At least 9 of the first 13 sites and 9 of the last 13 sites must be occupied by the bound at 115. At each shorter prefix, use the analogous inequality from its complementary interval. The program enumerates the 8,192 possible choices on each end. The prefix, rank and progression conditions leave 114 one-sided patterns.

After reflection and propagation on all relevant arithmetic windows, there are 5,149 surviving endpoint pairs. Choosing which parity has at least 38 points yields 10,208 branch labels. A tied 38:38 split is assigned to just one parity for each pair. The allocation chooses the side with fewer unconstrained subsets of the required size. When the two endpoint masks coincide, reflection already exchanges the parities.

Group labels that have identical constraints on the denser parity. Enumerate that parity by joining its two classes modulo 4. Both have at most 22 members. For each choice, the other parity is constrained by forbidden singletons, disjoint pairs, larger forbidden sets, and its own internal progressions. Matching bounds and greedy coloring give safe early exits. The remaining search selects a vertex or omits it, shortens affected forbidden sets and removes newly forbidden pairs. The five residue classes modulo 5 provide a further upper bound by summing the local maxima attainable in each class. Their minima are all set to zero in this run. Full details of the complementary search and its independent tests are in the preceding package. [Complementary search and checks](../aux120-127/README.md)

The completed computation covered **1,249 groups**, **10,208 distinct endpoint/parity cases** and **802,795,904 candidate denser-parity masks** after the preliminary filters, counting a shared group once. The original checkpointed run used one Apple arm64 CPU and 33.6 minutes of wall time, including short pauses for independent checks. It found no 76-point witness. The 73-point control survived the search with each choice of primary parity. A separate Python implementation regenerated both fixed and excluded positions for every endpoint pair and matched all 5,149 rows.

## Replay

The C++ programs require C++20 and the unsigned 128-bit integer type supplied by Clang and GCC. Python 3 suffices for the two checks.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify 128 76 > my-run.txt
python3 check_coverage.py verify 128 76 my-run.txt
python3 check_endpoints.py verify
c++ -O3 -std=c++20 positive.cpp -o positive
./positive
```

The same coverage check accepts the recorded `verification.txt`. The executable also supports `--group 0` through `--group 1248` after its length and target arguments. Each group regenerates the constraints before searching. The machine-independent checksums apply to the supplied text and source files. [Recorded enumeration](verification.txt) [Coverage report](coverage.txt) [Independent endpoint report](endpoints.txt) [Positive control](positive.txt) [SHA-256 hashes](SHA256SUMS)

The needed local ranks through 115 also have a complete source-independent replay. [Local upper bounds and witnesses](../finite115/README.md)
