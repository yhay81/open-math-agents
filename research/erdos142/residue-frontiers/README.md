# Residue counts in candidate six-term progression-free sets

Let A be a subset of {1,…,n} containing no six-term arithmetic progression with positive common difference. For the indicated sizes, the following minimum counts hold in the five residue classes modulo 5.

| n | Size of A at least | Each class of size ⌈n/5⌉ contains at least | Each class of size ⌊n/5⌋ contains at least |
| ---: | ---: | ---: | ---: |
| 203 | 124 | 4 | 4 |
| 204 | 125 | 4 | 4 |
| 249 | 149 | 4 | 3 |
| 253 | 152 | 4 | 3 |
| 254 | 153 | 4 | 3 |
| 309 | 177 | 4 | 3 |

These necessary conditions do not establish the existence of a set of the indicated size.

## Independent verification

Use a C++17 compiler with the GCC or Clang population-count and trailing-zero builtins. Run the following in this directory.

```sh
c++ -std=c++17 -O3 verify.cpp -o verify
./verify
```

The program uses one CPU core, needs no network or input files, and prints one confirmation per interval. Any failed check terminates with nonzero status. All masks use unsigned 64-bit integers. The largest fiber has 62 positions.

First, the verifier checks the maximum size of a six-term progression-free set in each consecutive interval of lengths 1 through 62. The proposed numbers agree with [OEIS A003005](https://oeis.org/A003005). For each length it exhibits a set of the stated size and searches exhaustively for a set with one extra point. The search prunes on arithmetic progressions and on interval bounds already proved for strictly shorter lengths. Thus the result does not require trusting the proposed numbers.

Fix one residue class, choose its exact cardinality t below the claimed minimum, and seek a set of exactly the indicated target size. Deletion outside that class reduces any larger counterexample to the target. The verified capacities bound the four other class sizes. The program runs through every size assignment compatible with the target and enumerates all permissible internal masks. Reflection x↦n+1−x removes duplicate classes of the same width.

A progression whose common difference is divisible by 5 stays in one class. For any other difference, its six residues run through all five classes, with only the first and last coinciding. If a progression contains exactly one point y in the distinguished class, y has index 1, 2, 3 or 4 with zero-based indexing. The verifier enumerates all such progressions. If the class is hit twice, its points must be the two endpoints, and the other four points then determine whether the pair is forbidden.

For each assignment of masks to three dense classes, the program considers every fourth mask. It records the distinguished points which pass the single-point tests and checks whether t of them satisfy every pair test. Here t≤3, so the distinguished class cannot contain an internal six-term progression. The zero-occupancy cases follow directly from the four other class capacities. A successful replay excludes every proposed counterexample.
