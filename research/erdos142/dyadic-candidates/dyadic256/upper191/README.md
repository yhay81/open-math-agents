# An upper bound of 191 for seven terms on 256 sites

For the ordinary interval [0,255], we obtain **190 ≤ r₇(256) ≤ 191**. The 190-point witness omits the digit 6 from each of its two lowest base-seven positions. This note supplies the exclusion of 192.

A set of size 192 could have half sizes 98+94, 97+95 or 96+96 because the rank at 128 is 98. The checker computes all 5,120 possibilities for the 98-point half and all 920,584 for the 97-point half. No right half of the required size exists in either case.

For the third split, at least one half must meet all seven residues modulo 7. To see this, first suppose the same residue is absent from both halves. The other six residue columns have lengths 36 or 37 and internally permit at most their length minus five, by five disjoint seven-term progressions. The empty column has length at least 36, giving at most 256−36−30=190 points. Otherwise two different residues are missing, one from each half. This deletes at least 36 sites. Five full columns and the two surviving partial columns contain at least 5×5+2×2=29 pairwise disjoint progressions. The total is thus at most 256−36−29=191.

Reflect the full interval if needed to put a 96-point half meeting every residue on the left. Its internal 64-site splits give the following complete counts, including their reflected orientations.

| Left–right sizes at length 128 | Candidates of size 96 meeting all seven residues |
|---|---:|
| 50+46 or 46+50 | 0 |
| 49+47 or 47+49 | 5,962 |
| 48+48 | 2,670 |

The 48-point left catalogue at length 64 has 5,019,911 members. During right-side completion of a half, an empty residue of the fixed left 64 sites must still have a point among the chosen or available right sites. This permits early rejection. Every one of the 8,632 resulting halves has no 96-point extension on the opposite side of the 256-site interval.

To reproduce all counts from first principles with Clang or GCC supporting unsigned 128-bit integers and C++20, run

```sh
c++ -O3 -std=c++20 check.cpp -o check
./check
```

The program uses a single core and no table files or external solver. It computes all interval ranks up to 64 and uses them to enumerate each half. It tests possible extensions by all progressions ending at a not-yet-fixed site. Greedy disjoint forbidden subsets and sums of exact ranks on 16-site blocks give upper bounds on the number of remaining chosen points. Larger suffix bounds use the certified 128-site rank and subadditivity. The checksum file covers this note and the complete verifier.
