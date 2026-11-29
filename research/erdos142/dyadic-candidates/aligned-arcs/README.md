# A 5/9 upper bound for unions of aligned open cells through denominator 18

Let B be a union of any of the open cells (i/q,(i+1)/q) on the circle, and suppose a locally integrable energy on B satisfies the four-term curvature inequality with some fixed positive multiplier and curvature constant. For each denominator q=6,…,18, |B|≤5/9, even when a different energy is used on each cell. On the ninth and eighteenth grids the two-interval construction attains 5/9 after deleting the grid boundary points. This finite assertion permits arbitrarily many selected cells on each tested grid. [Curvature inequality and attaining example](../FourArcOptimality.md)

Any larger board contains exactly ⌊5q/9⌋+1 selected cells after restriction. Rotations and reflections reduce their number as follows.

| q | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Boards | 3 | 4 | 5 | 7 | 16 | 20 | 38 | 57 | 126 | 185 | 375 | 600 | 912 |

For each board the certificate specifies a refinement r≥2 and a family of positively weighted four-term progressions. A site x denotes (x+1/2)/(qr). All sites belong to selected open cells. The total weight of endpoints equals the total weight of inner terms at every site. Local smoothing and the curvature inequality imply equal derivatives at all four terms of every progression in the family. Within a single cell the derivative is strictly increasing. The verifier joins equal vertices and detects a directed cycle of strict inequalities, giving a contradiction. It also reconstructs all board orbits itself.

Verification uses Python's standard library and exact integers. Run python3 verify.py in this directory. The optional search program uses SciPy to find candidate rows. [Integer checker](verify.py) · [All certificates](certificates.zip) · [Verified board counts](verification.txt)
