# Three maximum residue classes in the cyclic group of order 125

Let A be a subset of the cyclic group of order 125 with no five-term progression of nonzero common difference. Assume all five residue classes modulo 5 meet A and at least three contain 16 points. Then the sharp maximum of |A| is **60**.

The file `witness.txt` lists a 60-point example using representatives from 0 through 124. Its class sizes are 11, 1, 16, 16 and 16. The verifier checks all 125 starting points and all 124 nonzero differences directly on this example.

## Reduction to two exceptional classes

In each residue class r the coordinate (x−r)/5 lies in the cyclic group of order 25. The program `square.cpp` enumerates every 16- and 17-point subset of that group and tests every progression. Its maximum is 16. Each maximum set misses one residue class modulo 5 and contains four points in each of the other four classes. All 5 × 5⁴ = 3,125 sets of this form occur.

An invertible affine map can take the two exceptional residue classes to 0 and 1 in the chosen order. The maximum classes then lie at 2, 3 and 4. Apply a further affine bijection x ↦ x + 5(ux+v), with u and v taken modulo 25. On a point x = r + 5z this replaces z by z + ur + v + 5uz modulo 25. First choose u and v modulo 5 so the omitted middle digit in classes 2 and 3 is 0 in each. The two linear equations have a unique solution since the class indices differ by 1. Now adding 5u′ and 5v′ to u and v shifts the final high digit in those classes by 2u′+v′ and 3u′+v′. Independently prescribe that the missing high digit above middle digit 1 in both classes is 0. There are 125 choices for each normalized maximum class and 3,125 for the last. Thus 48,828,125 configurations cover every relevant affine orbit.

For each configuration make a bipartite graph on the 25 possible points of each exceptional class. Pair (x,y) is allowed exactly when adjoining those two points to the fixed three classes creates no progression whose common difference is a unit modulo 125. Each such progression visits each residue class once. The program enumerates these progressions by start and difference, using the two residues 1 and 2 modulo 5 for the difference. Reversal covers residues 3 and 4. For each pair there are exactly ten tested progressions up to reversal. A legal completion is therefore a complete bipartite subgraph whose point sets separately avoid five-term progressions in the group of order 25.

## Checking the sharp bound

If a completion of size at least 13 meets both exceptional classes, delete points until its size is 13 while keeping them both nonempty. Orient the smaller side to the left, so at least seven vertices lie on the right. If the left side has just one vertex, test whether its neighborhood contains a free set of twelve. Otherwise choose two left vertices and enumerate all subsets of their common neighborhood of size 7 through 11. Whenever such a set of right vertices is free, intersect its reverse neighborhoods and test whether the intersection contains a free left side of the required size. To test a free-subset query, take any progression in the candidate set and branch on the deletion of each of its five members. Every free subset occurs in at least one of those branches. Both graph orientations are tested.

The exhaustive check found zero 13-point completions. On the witness it also finds a 12-point completion by exactly the same routine. The separate maximization program `independent.cpp` uses the same progression incidence tables with a different completion search. Its five shards give maxima 12, 11, 12, 11 and 11 respectively.

## Reproduction

Use a C++20 compiler. Run in this directory.

```sh
c++ -O3 -std=c++20 square.cpp -o square
./square
c++ -O3 -std=c++20 verify.cpp -o verify
./verify witness.txt
```

The check also accepts consecutive shard bounds, for example `./verify witness.txt 0 24`. The five disjoint ranges in `verification.txt` exhaust indices 0 through 124, with 9,765,625 configurations apiece. To repeat the second maximization, compile `independent.cpp` with the same flags and run `./independent 0 24`, then repeat with the remaining four ranges. `independent.txt` records its outputs.

The theorem concerns the cyclic group and assumes that three residue classes have maximum size. It implies that a free set of at least 61 points meeting all five classes has at most two maximum classes. If one class is empty and three others have size 16, the elementary fiber bound is 64. Equality then means that the fourth nonempty class also has size 16. Checking sets with fewer than three maximum classes requires a separate argument.
