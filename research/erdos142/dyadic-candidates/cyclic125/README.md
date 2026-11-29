# Five-term arithmetic progressions in the cyclic group of order 125

A finite exhaustive computation gives
\[
\alpha(125,5)=64.
\]
Here a forbidden progression has the form \(a,a+d,a+2d,a+3d,a+4d\) in \(\mathbb Z/125\mathbb Z\), with \(d\ne0\). This includes progressions wrapping around 125. Lorenz and Stephanie Halbeisen explicitly asked about this case in 2005, at the end of §3 on p. 123 of [Avoiding arithmetic progressions in cyclic groups](https://ems.press/content/serial-article-files/45272), [DOI](https://doi.org/10.4171/EM/16).

The lower bound is their product construction. Take the numbers whose three base-five digits all lie in \(\{0,1,2,3\}\). The lowest nonzero base-five digit of any common difference visits all five digit values. The set has bit mask 19168086125221372181348859375, with bit zero representing the residue zero. The upper bound is a computer-assisted proof. A single standard Python 3 script and three C++20 programs reproduce it from integers alone. Run

```sh
./run.sh
```

The stages run sequentially, using one core. Their generated tables and executables go in a temporary directory. Replays should report 32,655 occupation matrices, 31 passing the centroid equations, and zero surviving triples among 240,625,000 checked. The sources embed checks for all three totals. No solver library is required.

## Encoding the columns

It suffices to rule out a 65-point set \(A\), by deleting points from any larger example. For each \(x\in\{0,\ldots,24\}\) let
\[
Y_x=\{y\in\mathbb F_5:x+25y\in A\},\qquad n_x=|Y_x|.
\]
Every \(n_x\le4\), because the vertical column itself is a progression. There are five low rows indexed by \(g=x\bmod5\). Each row, after subtracting \(g\) and dividing by five, is a progression-free subset of \(\mathbb Z/25\mathbb Z\). Its five column sizes, in the order \(x=g+5i\) for \(0\le i<5\), have code \(\sum_i n_{g+5i}5^i\).

Two local tables can be built by enumerating all \(2^{25}\) subsets of 25 points.

- The cyclic table accepts the five column sizes of any progression-free subset of \(\mathbb Z/25\mathbb Z\).
- The plane table accepts the column sizes of any subset of \(\mathbb F_5^2\) containing no affine line. The lines consist of the five vertical columns and the 25 graphs \(y=si+t\).

The programs initially flag the forbidden sets, then propagate each flag to its supersets, one bit position at a time. The transformation is exact by induction over the bit positions.

For the plane table, consider any ordered progression in \(\mathbb Z/25\mathbb Z\) of unit step, represented by the integers \(a+id\), \(0\le i<5\). Put \(x_i=(a+id)\bmod25\) and \(b_i=\lfloor(a+id)/25\rfloor\bmod5\). The corrected columns \(Y_{x_i}-b_i\) contain no affine line. A graph \(y=si+t\) would lift to five terms of a progression in \(A\) of step \(d+25s\). The plane table may index the five columns by \(x_i\bmod5\), since this is an invertible affine change of the index \(i\). The Python checker independently compares the 25 lifted lines of every oriented base progression with the original cyclic progressions. It finds exactly 250 transverse base sets, accounting for 6,250 of the 7,525 forbidden sets upstairs.

## Enumerating the occupation matrices

Let \(H=\{x:n_x=4\}\). If \(n_x>0\) then \(H\cup\{x\}\) is progression-free in \(\mathbb Z/25\mathbb Z\). Indeed, a contrary five-term progression would have four columns in \(H\) and one nonempty distinguished column. Fix a point of the distinguished column. The common difference upstairs has five possible lifts. At each other index, a nonzero difference of indices modulo five means that at most one lift hits its one missing digit. At most four lifts are excluded. This argument also covers base progressions of order five, and implies that \(H\) itself is progression-free.

The cyclic table verifies that every valid size vector \(v\) satisfies \(\sum_i v_i\le 12+\#\{i:v_i=4\}\). Summing over all five rows gives \(|H|\ge5\) for an example of size 65. The first program enumerates every cyclic progression-free \(H\) of size at least five up to invertible affine maps on \(\mathbb Z/25\mathbb Z\). Each such map lifts to an invertible affine map of \(\mathbb Z/125\mathbb Z\).

For each representative, the allowable support is
\[
 F=\{x:H\cup\{x\}\text{ is progression-free in }\mathbb Z/25\mathbb Z\}.
\]
The program tries the valid local row vectors whose entries equal four exactly on \(H\), and vanish outside \(F\). The sum of the individual row maxima eliminates all but 1,460 representatives. During the recursion an unassigned cell gets lower bound four on \(H\) and zero otherwise. The plane table is downward closed, so a failed partial plane test excludes every completion. The exact sum of 65 and all the transverse plane tests leave 32,655 matrices in 159 orbits of heavy supports.

## The centroid equations

When \(Y_x\) is nonempty define \(z_x=(\sum_{y\in Y_x}y)/|Y_x|\in\mathbb F_5\). An empty column has auxiliary coordinate zero. For each table and each ordered size vector, the second program enumerates all valid 25-point masks and spans their vectors \((z_0,\ldots,z_4,1)\) over \(\mathbb F_5\). A basis of the orthogonal complement yields every affine linear equation shared by that local collection. Coordinates for empty columns can be omitted, since they vanish in every vector. The implementation discards the corresponding tautological equations.

For a transverse progression the coordinate to substitute is \(z_{x_i}-b_i\) at each occupied column, because subtracting \(b_i\) translates its centroid. For a low cyclic row the coordinates are already in the table coordinates. The program assembles the equations from all 255 sections in 25 variables and checks consistency by Gaussian elimination modulo five. It uses one orientation of each transverse base set. Every equation it uses is necessary. This leaves 31 matrices. In every surviving matrix the first two rows have column sizes \((4,4,4,4,0)\).

## Checking actual point sets in the 31 cases

The final C++ program works directly with the original cyclic progressions. For each row profile in the 31 cases it tabulates every possible actual progression-free 25-point row mask having that profile. The two 16-point rows each have 625 possibilities, since each of their four nonempty columns has one missing digit. We may require their first columns, at base cells 0 and 1 respectively, to miss the top digit zero. The affine maps
\[
 x\longmapsto(1+25s)x+25t\pmod {125}
\]
fix every base cell and translate its top digit by \(s(x\bmod5)+t\). The two missing digits in base cells 0 and 1 can therefore be placed independently. This leaves 125 possibilities for each 16-point row.

For each normalized pair, choose the remaining row with the smallest domain and try every one of its actual masks. For a point \(u\) in the fourth row and a point \(v\) in the fifth, mark the pair forbidden exactly when one of the original 6,250 transverse progressions contains \(u,v\) and selected points in the three fixed rows. If selecting \(u\) leaves too few allowable points in even one prescribed column of the fifth row, \(u\) cannot occur. If a column in the fourth row now has fewer candidates than its prescribed size, the fixed triple cannot extend. This eliminates every one of the 240,625,000 triples. The program also contains an exact two-row compatibility check for any triple passing the earlier test. That branch is never needed here.

The verified equality concerns \(p=5\). The all-primes question posed in the paper and the asymptotic integer-interval Erdős problem are separate statements.
