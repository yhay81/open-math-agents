# Exact ordinary seven-term progression ranks at 256, 257 and 258

Let $r_7(n)$ be the maximum size of a subset of $[0,n)$ containing no positive-difference seven-term arithmetic progression. The three exact values are

| $n$ | 256 | 257 | 258 |
|---|---:|---:|---:|
| $r_7(n)$ | 190 | 191 | 192 |

In each interval, choose every $x$ whose two lowest base-seven digits are at most five. A progression with difference indivisible by seven meets the forbidden units digit. A difference divisible by seven exactly once encounters the forbidden next digit. A positive difference divisible by 49 has span at least 294. The resulting set has $n-66$ sites in each of the three intervals. Since $r_7(n+1)\le r_7(n)+1$, it suffices to exclude 191 sites in $[0,256)$.

## Run the complete finite proof

With Python 3 and a C++20 compiler supporting unsigned 128-bit integers, run `python3 replay.py`. The script builds the two programs and runs them sequentially in a fresh temporary directory. All ranks, masks and allowed residue patterns are derived within the programs. No precomputed tables or solver are required. The SHA256 manifest covers the complete source. The `middle audit` mode separately checks 16 local maxima by unrestricted exhaustive search and 170 globally valid affine examples by directly generating their forbidden sites.

## Reducing to the two boundary quarters

Call a half *positive* if it meets all seven residue classes modulo seven. The first program, `classes.cpp`, computes ordinary interval ranks through 64 by induction on length, enumerates all extremal 98-point halves of length 128 and checks that none can accept a further point. Every larger set would extend a 98-point subset. This gives the upper bound 98 on both half sizes. A 191-point set must therefore split as $98+93$, $97+94$ or $96+95$. Reflection allows either half to be inspected first.

First suppose both halves miss some residue. If the same residue is absent from both, this discards at least 36 sites, and five disjoint seven-term progressions in each remaining full residue column force 30 further omissions. If different residues are absent, at least 36 sites are already omitted. The five untouched full columns and the two surviving half-columns contain at least $5\cdot5+2\cdot2=29$ disjoint seven-term progressions. To reach 191, both bounds must be attained exactly. Only 22 ordered pairs of missing residues qualify. In each of their seven columns the program enumerates every choice with the prescribed minimum number of holes, first checking internal progressions. For every progression crossing between columns, at least one of the seven column choices must omit its site. Branching on these requirements discharges all 22 pairs.

The remaining cases have a positive half. The completion test in `classes.cpp` fixes one half, enumerates all progressions intersecting the other, and deletes any forced singleton. On the remaining forbidden subsets, a family of disjoint subsets requires that many omissions. The complete search branches on deleting one of the optional members of an active forbidden subset. If the fixed half misses a residue, the opposite half must now be positive. The following rows give the total counts across both necessary orientations within a half.

| Fixed 128-site half | Candidates | Opposite size | Compatible completions |
|---|---:|---:|---:|
| 98 points | 5,120 | 93 | 0 |
| 97 points | 920,584 | 94 | 0 |
| 96 points, positive | 8,632 | 95 | 0 |
| 95 points, positive, quarter split 50+45 or 49+46 in either order | 805,038 | 96 | 0 |

Thus orient the full interval with a positive 95-point half on $[0,128)$ and a 96-point half with a missing residue on $[128,256)$. The quarters of the positive half must contain 47 and 48 points in some order.

## The remaining 47+48 quarter split

For any currently chosen subset $L\subset[0,128)$, each progression with six points in $L$ and just its last point to the right forbids that last point. Number the right-half sites from zero. A forbidden site at index $i$ of this type requires $d\ge i+1$ and $6d\le128+i$, hence $i\le24$. At most four such positions need recording in any residue column.

Fix a residue modulo seven. The left and right parts of its column each have 18 or 19 sites. Write $n_l,n_r$ for their lengths and $P$ for the subset already chosen on the left. A right subset has at most $n_r-2$ sites, by two disjoint ordinary seven-term progressions. The joint column has at most $n_l+n_r-5$ sites by five such progressions. Starting at the smaller of these two applicable right bounds, the checker tests every right subset within two points of $n_r-2$. It checks the forbidden sites and every internal progression in the joined column. If none works, it uses the smaller of the joint bound and $n_r-5$. Write $c_r$ for this resulting upper bound in residue $r$. Because one residue is absent on the right, the necessary condition is

$$\sum_r c_r-\min_r c_r\ge96.$$

Each column bound can only decrease when a new point is chosen or a right site is forbidden. The condition may therefore be applied while a quarter is only partly known. `middle.cpp` first chooses the adjacent quarter in $[64,128)$ in decreasing order, maintaining this bound and precluding any internal progression. It then fixes that quarter, reflects the coordinate order inside the positive half and chooses points of the final quarter $[0,64)$, maintaining the same bounds in their original physical coordinates. A completed 95-point half must meet all seven residue classes. The exact ranks through 64 and disjoint 16-site rank bounds are used to stop branches with insufficient remaining capacity. The four highest bits of the adjacent quarter divide each orientation into 16 disjoint exhaustive branches.

| Adjacent quarter count | Kept after the first quarter | Positive 95-point halves left after completing the other quarter |
|---:|---:|---:|
| 47 | 154,164 | 0 |
| 48 | 2,109 | 0 |

The counts after the first quarter, in order of the four-bit prefix from 0 to 15, are listed below for replay comparisons.

```
47   0 220 383 4832 187 4800 3597 11317 60 2214 5307 41775 1253 27793 14853 35573
48   0 0 0 50 0 49 35 109 0 6 45 824 0 374 186 431
```

The 48-point orientation was also checked by filtering the entire independently enumerated catalogue of 5,019,911 internally valid 48-point quarters. Both routes select the same 79 masks in the finer branch with top byte 239.
