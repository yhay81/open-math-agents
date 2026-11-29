# Eight-term progressions on the interval of length 128

Let \(r_8(n)\) denote the largest size of a subset of \(\{0,\ldots,n-1\}\) containing no eight-term arithmetic progression of positive common difference. A finite exhaustive computation gives **\(r_8(128)=99\)**.

The lower-bound witness, with the least significant bit denoting residue zero, is the 128-bit integer **318344869274097583060233471983290924927**. It has 99 set bits and the checker tests all 18 possible common differences.

For the upper bound, it suffices to exclude an example of exactly 100 points. A larger example could be thinned to that size. The verifier computes all maxima through length 64 with no external inputs, obtaining \(r_8(64)=51\). Karl Rubin also reports this value in his 1973 [Table I](https://oeis.org/A003002/a003002.pdf). By reflection of the full interval, the two 64-point halves of an example of size 100 must have sizes either 51 and 49, or 50 and 50.

The 51-point left half has exactly 3,704 possibilities. The 50-point left half has 1,083,196. For every fixed left choice the right half is searched in increasing order, requiring 49 or 50 chosen sites respectively. For an eight-term progression ending at a right site, all its predecessors are either in the fixed left half or earlier in the right half. If a required left point is absent, the constraint is already satisfied. When the left points are all present and no further right predecessor is needed, the terminal site is forbidden. Otherwise the verifier records the set of right predecessors which together forbid the terminal site. This covers internal right-half progressions as well as the ones crossing the midpoint.

The right search discards a partial branch only when the remaining suffix rank or the number of available sites is too small. Neither of the two splits admits a completion.

To reproduce the proof using a C++20 compiler, run

```sh
c++ -O3 -std=c++20 check.cpp -o check
./check
```

The verifier uses one core, standard library types, and no external tables or SAT solver.
