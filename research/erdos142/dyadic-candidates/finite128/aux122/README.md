# An auxiliary upper bound for five-term progression-free sets

Every set of 73 integers in [1,122] contains a five-term arithmetic progression with positive step. Consequently r₅(122) ≤ 72, r₅(123) ≤ 73 and r₅(124) ≤ 74. Adding one site to an interval increases the maximum by at most one.

The first and last seven sites of a hypothetical 73-point set would each contain at least six points, since the other 115 sites contain at most 67. The only numerical premise taken from a table is r₅(115) ≤ 67. The verifier proves every shorter rank it uses by induction through length 51. [OEIS A003004](https://oeis.org/A003004/b003004.txt)

After propagation of the short interval bounds, up to reflection there are four endpoint cases. Two require both possible choices of the denser parity. The program enumerates all admissible subsets of that parity by joining its two classes modulo four, and bounds the complementary parity by disjoint forbidden pairs or, if necessary, exhaustive deletion of members of a forbidden subset. Some branches share a dense-parity enumeration whenever they have identical fixed positions on that parity and identical projected forbidden subsets. In this particular run the six branches form six singleton groups.

The input run is fixed at 122 sites and target 73. The generic source also contains auxiliary entries for 122 through 124; the loop that builds the window constraints uses only lengths strictly smaller than 122 on this input. The verifier for the dyadic bound r₅(128) ≤ 76 independently uses the same single numerical premise.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify 122 73
```

The replay checked 89,579,949 dense-parity masks across the six branches. The complete transcript records the individual counts. The original one-core run took 188.23 seconds elapsed and 181.18 seconds of user CPU time, with 459,112,448 bytes maximum resident memory. [Complete transcript](verification.txt)

The source SHA-256 is `047cb9471014b2408073571b87307f293f8cfe165a8667d3219ee05556e05dc6`. The transcript SHA-256 is `f44bf048971c0791d651c84db97a6a69c089fac8a1b42627be83c1cab48cf343`.

A direct lower-bound check gives 70 points on 122 sites, 71 on 123, 72 on 124 and 73 on 126. These are translates and restrictions of a 73-point mask from the event witness search. The standalone Python check reconstructs each subset and tests every pair of starting point and positive step. [Lower-bound check](check_lower.py) [Expected output](control.txt)

Combining the 122- and 128-site certificates with the complete published table improves interval-cover upper bounds at infinitely many dyadic scales. [Exact periodic comparison](DyadicCover.md)
