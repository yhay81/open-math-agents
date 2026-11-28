# An occupancy bound on both parities for five-term progression-free sets in [1,128]

If a proper five-term arithmetic-progression-free set in \([1,128]\) has size \(m\ge74\), each of its even and odd parts has size between \(m-41\) and 41. At size 74 this gives the interval 33 through 41. The assertion is conditional on the existence of a set of that size.

The certificate is a standalone C++20 file. It uses no external rank table. Compile and run the positive control and the three exhaustive cases using

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify 44 70
./verify 44 74
./verify 43 74
./verify 42 74
```

On coordinates 0 through 127, reflection interchanges the parities. Fix the even side and compress it to 0 through 63. Its internal progressions correspond exactly to the five-term progressions of this shorter interval. Enumerating complements of fixed cardinality in 32 bits shows that a half of length 32 contains at most 22 points. It suffices to test size 23 for this upper bound, since every larger set contains a 23-subset. This limits each parity to 44. Concatenating all pairs of admissible length-32 masks of the required total size and checking every difference in the result gives these counts.

| Size of fixed side | Pairs of half-masks | Admissible fixed sides | Required opposite size |
|---:|---:|---:|---:|
| 44 | 555,025 | 16 | 30 |
| 43 | 34,520,320 | 1,152 | 31 |
| 42 | 1,032,677,394 | 40,043 | 32 |

For each fixed side, take every five-term progression of the 128-site interval whose even points all belong to the fixed side. The odd points of this progression give a forbidden subset of the opposite side. Rows wholly in the fixed side have already been checked. Two-point rows form a graph of incompatible pairs. The search extends a clique in its complement and enforces the remaining hyperedges. As soon as all but one vertex of a forbidden hyperedge have been chosen, the last vertex is removed. If exactly two remain possible, their compatibility edge is removed in the child search. When one of the edge vertices has already been excluded, the hyperedge is automatically satisfied. Adding a vertex affects only the hyperedges containing it. Each greedy color class is independent in the compatibility graph, so the number of colors bounds the number of further choices. Backtracking retains every possible completion consistent with these rules. The code has no iteration, node or time limit.

The three cases finish with `EXHAUSTED`. The control produces 70 points, 44 of them belonging to the fixed parity. For any larger set of size \(m\ge74\) with at least 42 sites of one parity, one could retain 74 sites including at least 42 of that parity. The three cases exclude that possibility. Subtracting the bound 41 from \(m\) gives the lower bound for the other parity.
