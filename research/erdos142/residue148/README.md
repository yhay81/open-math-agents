# A necessary condition for a 96-point six-term-progression-free set in [148]

Every 96-element subset of `{1, …, 148}` that avoids nonconstant six-term arithmetic progressions must have **at least seven elements in each residue class modulo five**. This finite computation leaves open whether a 96-element set exists. The endpoint argument uses the published value $r_6(147)=95$. [OEIS A003005, term 147](https://oeis.org/A003005/b003005.txt)

## Why the search is exhaustive

1. Both 1 and 148 must be present. If either endpoint were absent, all 96 elements would lie in an interval of length 147.
2. Use zero-based indices `i = x − 1` for the computation. The five residue classes then have lengths 30, 30, 30, 29 and 29. Inside one class, division of the differences by five preserves six-term arithmetic progressions. The program independently enumerates eligible local subsets by growing them in increasing order. Adding an element is forbidden precisely when it completes a progression ending there. The computed maximum is 23 at either length.
3. Suppose one class has at most six elements. Every other class must contain at least $96-6-3\cdot23=21$ elements. Four classes contain at most $4\cdot23=92$, so a sparse class of size zero, one, two or three is impossible. The program enumerates all choices for the four dense classes with sum at least 90. The remaining class must supply exactly 96 minus this sum, a number from four through six.
4. A sparse coordinate is unavailable if it completes a progression whose other five entries lie in the chosen dense classes. The program first applies this test and the endpoint requirement. For every surviving choice it enumerates the sparse subsets of the required size and checks all six-term progressions directly. Reflection $i\mapsto147-i$ has three orbits on the zero-based residue classes, namely `{0,2}`, `{1}` and `{3,4}`.

| Representative sparse class (zero-based) | Dense quadruples | Quadruples requiring full verification |
|---|---:|---:|
| 1 | 519,405,312 | 0 |
| 0 | 557,438,520 | 1 |
| 3 | 7,519,479,552 | 0 |
| **Total** | **8,596,323,384** | **1** |

The single surviving quadruple fails the final progression check.

## Replay

Use a C++17 compiler with GCC or Clang builtins. Assertions check the independently enumerated local maxima. Keep assertions enabled.

```sh
c++ -O3 -std=c++17 Sparse148.cpp -o sparse148
./sparse148 6
./sparse148 5
```

The transcripts in [cutoff6.txt](cutoff6.txt) and [cutoff5.txt](cutoff5.txt) give the exact output. Both proof runs exit with status zero. The first argument is the maximum tested size of the sparse class, from four to six. The optional second argument sets the total size to 95 or 96 and defaults to 96.

The following positive control lowers the target to the attainable value 95 while retaining the endpoint constraints. The program prints the first witness and exits with status 2 when it finds a set. The Python check independently tries every pair of distinct elements as the first two terms of a progression.

```sh
./sparse148 4 95 > control.txt
python3 verify_positive.py control.txt
```

The first witness can depend on the compiler’s ordering of equal-sized local sets. The recorded witness has 95 distinct points, contains both endpoints and has residue counts `[23, 4, 23, 22, 23]` in ordinary residue order. [Witness](positive.txt) · [Independent verification](positive-check.txt)
