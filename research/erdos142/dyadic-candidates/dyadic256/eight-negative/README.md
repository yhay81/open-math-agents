# A 98-point half of a prospective 196-point eight-term-free set

Suppose a 256-site eight-term-progression-free set has 196 points. The [128-site classification and four packings](../eight196/README.md) force 98 points in each 128-site half. Both halves must meet every residue modulo seven. The exhaustive calculation excludes all 1,180,980 potential halves omitting a residue, with 708,565,793 recursive nodes over the opposite halves.

## Candidates with an empty residue

The columns modulo seven in a 128-site interval consist of two columns of length 19 and five of length 18. Each column must omit at least two sites because it contains two disjoint eight-term progressions. If one column is empty, reaching 98 requires this empty column to have length 18 and every other column to omit exactly two sites. Enumeration of pairs of holes proves there are nine choices on a length-18 column and six on a length-19 column. Any choices work together since a progression with step coprime to seven visits the empty column. There are exactly 5 × 9⁴ × 6² = 1,180,980 oriented 98-point masks of this kind.

If both halves omit the same full-interval residue, each of the other six columns of length 36 or 37 must omit at least five sites. The verifier checks each of the four-hole subsets at length 36 against all eight-term progressions. This lower bound on the required holes also applies to length 37. If the halves omit different residues, five full columns must omit at least five each. The two exceptional columns each retain at most a single 18- or 19-site half-column, which must itself omit at least two. Since each missing half-column has length at least 18, the total does not exceed 256−2×18−5×5−2×2=191. With a common empty residue, the total is at most 256−36−6×5=190. Therefore a prospective opposite half must meet every full-interval residue.

## Completing a fixed half

For each candidate left mask the verifier instantiates every eight-term progression that reaches the right half. A missing left site satisfies the constraint. Otherwise the right sites of that progression require a hole. A singleton is a forced hole. A larger residual containing a previously recorded pair can be omitted. The recursion chooses a still unhit constraint, and tries each eligible site in order as its first missing point. Disjoint remaining obligations require distinct holes. A residue with just one surviving site forces that site to be selected. The recursion rejects when fewer than 98 right sites can survive.

Use a C++20 compiler with 128-bit integer support and one core.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
```
