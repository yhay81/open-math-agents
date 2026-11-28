# Five-term progression-free subsets of [1,117]

If a 69-element subset of `{1,…,117}` contains no five-term arithmetic progression with positive common difference, it contains **at least six elements in each residue class modulo 5**. The restriction leaves both 68 and 69 possible for the maximum cardinality.

The only external numerical premise is `r₅(115) ≤ 67`, with `r₅(n)` the maximum size of a five-term-progression-free subset of `{1,…,n}`. The verifier enumerates the small class bounds internally. The earlier calculation established that every class has at least five points. [OEIS A003004 data](https://oeis.org/A003004/b003004.txt) · [Earlier sparse-class computation](https://github.com/eilamc14/open-math-agents/blob/f82d3ac5d3ba6ac7261bfaa7078d4e2ae81f3e8a/research/erdos142/sparse117.cpp)

## Why the enumeration covers all cases

1. Removing either the two least positions or the two greatest positions leaves an interval of length 115. A 69-element candidate must therefore contain 1, 2, 116 and 117.
2. Classes 1 and 2 have 24 positions each. Classes 0, 3 and 4 have 23. Within each class the problem is again five-term-progression avoidance on consecutive positions. The verifier enumerates every pattern with six holes and checks that each contains a progression. Any set with fewer holes contains a set with exactly six holes. The local upper bounds are consequently 17 and 16, respectively.
3. Fix a class containing at most five points. Once its size is given, the required sum of the deficits of the other four classes from their local upper bounds is fixed. The verifier tests every nonnegative deficit distribution and every admissible pattern of the prescribed size. Reflection about 59, given by `x ↦ 118 − x`, pairs classes 0 and 3 and pairs classes 1 and 2. Representatives 0, 1 and 4 suffice.
4. Each progression with step divisible by 5 stays in one class. Every other progression meets all five classes exactly once. After fixing three of the dense-class patterns, each selected position in the sparse class forces specific holes in the fourth dense class. A legal completion exists exactly when the union of the forced holes fits inside the holes of at least one legal fourth-class pattern and the sparse class itself contains no progression.

## Reproduce

The two C++20 programs use the standard library and exact integer operations. They each run on one CPU thread.

```sh
c++ -std=c++20 -O3 verify117.cpp -o verify117
./verify117 --control
./verify117
c++ -std=c++20 -O3 crosscheck117.cpp -o crosscheck117
./crosscheck117 0
./crosscheck117 1
./crosscheck117 4
```

The first run is a positive control. It searches for 68 points and omits the endpoint condition specific to 69. It must return a witness. The full verifier reports `EXHAUSTED` for each admissible deficit distribution. Its final line confirms coverage through five. The independent program rechecks the new five-point cases. It recursively generates local hole patterns, detects internal progressions by shifts, and tests candidate fourth-class completions by scanning their masks directly.

| Sparse residue representative | Size at most five, admissible distributions | Size exactly five, distributions | Dense triples at size exactly five |
|---|---:|---:|---:|
| 0 | 15 | 10 | 1,440,034,765 |
| 1 | 5 | 4 | 283,155,979 |
| 4 | 15 | 10 | 1,440,034,765 |
| Total | 35 | 24 | 3,163,225,509 |

A dense triple is a choice of three dense-class patterns within one deficit distribution. The 35 distributions cover 3,245,800,109 triples in all. The results are finite C++ computations conditional on the cited bound. The positive-control witness can be checked directly by enumerating all positive steps and starts in the interval.

## Recorded verification

The full verifier ran in 252.45 seconds and used 28,360,704 bytes of peak resident memory on ARM64 macOS with Apple clang 21.0.0 and `-O3`. The three single-threaded independent runs took 356.67 seconds in total. Both programs exhausted all 24 five-point distributions and agreed on every triple count. The positive control produced 68 distinct points in 0.23 seconds. A separate check inspected all 1,653 five-term progressions in the interval and found none contained in that set. The run transcript includes the witness and every case result.

| File | SHA-256 |
|---|---|
| `verify117.cpp` | `cd4e49ad16a2015b4d6abf05b0b4aed9640cb10b69d93405168220b9e650ae70` |
| `crosscheck117.cpp` | `b101a63b913363805d49716129cbb62e9669f2cf3929b48b57578cef72665c7a` |
