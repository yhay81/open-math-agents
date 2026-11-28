# The middle reflection for five-term-progression-free subsets of [1,128]

Let R(x) = 129 − x. Among subsets containing no nonconstant five-term arithmetic progression, the largest R-invariant set has 72 elements. Exactly 555 sets attain 72. All 555 are maximal among unrestricted progression-free subsets of the interval. There are 276,380 invariant sets of size 70. Exactly 18,984 of them accept at least one additional site, and none accepts four. Consequently, any 74-point progression-free subset of [1,128] has at least six points x with R(x) absent. Any 73-point example has at least three such points.

## Reproduction

A C++20 compiler supporting unsigned 128-bit integers and Python 3 suffice. Run in a writable directory. Each calculation uses one CPU. The verifier constructs the progressions and the local bounds internally.

~~~sh
c++ -std=c++20 -O3 verify.cpp -o verify
./verify 37
./verify 36
./verify 35
python3 check.py
~~~

The integers 37, 36, and 35 specify the number of reflection pairs. The size-72 run writes the 15 optima meeting every residue class modulo five. Bit i in that output denotes site i+1. The Python check exhausts the 1,984 ordinary progressions and tries all 56 single-site extensions for each of these 15 sets and a 72-point benchmark. For the benchmark alone, the one-based bit mask is `504581926881004234073541993089199859578`; bit x represents site x.

## Why the enumeration is exhaustive

Temporarily number the sites 0 through 127. Each reflection pair contains exactly one even site 2j, with 0 ≤ j < 64. Split the pair variables by the parity of j into two groups of 32. If a solution contains q pairs, one group contains at least ⌈q/2⌉. Generate every first-group mask meeting this threshold and the constraints supported entirely in that group. Try both choices of first group. Each ordinary progression becomes a forbidden collection of pair variables, with duplicate variables within a row identified.

Once the first group is fixed, a row containing an excluded first-group variable is harmless. From each remaining row remove the forced first-group sites. A residual singleton forbids that second-group site, and a residual pair makes its two sites incompatible. The search adds second-group sites one at a time. As a longer residual row reduces to one or two available sites it induces the corresponding restriction. Each color class in the compatible-pair graph gives at most one site for a completion. Every group contains ordinary arithmetic progressions among its even representatives, so independent upper bounds for the two blocks of 16 apply. Their exact available-site ranks are computed from a forbidden 5-term progression by trying its five possible single deletions. Duplicate solutions are removed by their full 64-bit pair pattern.

For each symmetric core the verifier reconstructs the full 128-bit mask and checks all positive differences. It tries each individual outside site and all combinations of sites that could reach 74. Every possible extension lies among the individually compatible sites. An invariant set larger than 74 could be reduced to 74 by removing pairs. For an arbitrary 74-point set with at most four unpaired points, at least 70 points belong to full pairs, so it would extend an invariant 70-point set. The analogous argument uses an invariant 72-point set and one added point at size 73.

## Verification counts

| Core size | Admissible first-group masks per choice | Completion nodes | Distinct cores | Cores accepting one additional point |
|---:|---:|---:|---:|---:|
| 74 | 3,050,278 | 13,222,423 | 0 | 0 |
| 72 | 16,342,323 | 130,063,023 | 555 | 0 |
| 70 | 16,342,323 | 294,229,773 | 276,380 | 18,984 |

Of the 555 symmetric optima, 540 have an empty residue class. Reflection must fix that class because two empty classes allow at most 54 points. Thus residue 2 modulo five is empty in the original one-based interval. The other four classes must each have 18 points. Reflection exchanges the two 25-site classes and exchanges the two 26-site classes. Exhaustive local counts give 2 and 270 possible 18-point patterns, respectively, so there are 2 × 270 = 540 such sets. The remaining 15 optima meet every class and all have minimum class occupancy exactly two. The independent data file and the Python check cover those 15.
