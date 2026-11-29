# Bounds for cyclic seven-term progressions modulo 343

Write \(\alpha(n,k)\) for the largest subset of \(\mathbb Z/n\mathbb Z\) containing no progression \(a,a+d,\ldots,a+(k-1)d\) of nonzero common difference. A finite computation gives
\[
216\le\alpha(343,7)\le224.
\]
The lower bound follows by taking every number with its three base-seven digits in \(\{0,\ldots,5\}\). The lowest digit in which a nonzero common difference is nonzero takes all seven values along the progression. This is the product construction of Halbeisen and Halbeisen in [Avoiding arithmetic progressions in cyclic groups](https://ems.press/content/serial-article-files/45272), which asks whether the lower bound is exact.

Run `./run.sh` with a C++20 compiler and Python 3. The script uses one core and a temporary directory. The proof has three finite parts. None requires a SAT solver.

## Local seven-row table modulo 49

A subset of \(\mathbb Z/49\mathbb Z\) is called positive here if it meets all seven residue classes modulo seven. Its ordered row sizes belong to \(\{1,\ldots,6\}^7\). Its sorted row sizes form a multiset.

1. A positive seven-term-progression-free subset has at most 32 points. The mask 557331324567136 realizes 32, with bit zero denoting residue zero.
2. At size 32 only the multisets \((1,1,6,6,6,6,6)\) and \((1,2,5,6,6,6,6)\) need to be retained.
3. The 35 multisets listed in `forbidden.txt`, of sizes 29 through 31, are impossible. The subsequent calculation only uses this list of exclusions.

To verify each exclusion, `local49.cpp` enumerates every ordered row profile with that multiset up to the affine permutations of \(\mathbb F_7\). To bound the maximum by 32, it checks all 113 orbits of positive profiles of size 33. A larger positive set can be thinned to size 33 while retaining all seven rows. In any two distinct rows one may translate the respective top digits independently by using \(x\mapsto(1+7s)x+7t\). Since each row contains at most six points, one can require the zeroth upper digit to be absent in each of those two rows.

For each normalized case the direct search chooses the complete set of remaining points in one undecided row, with all options of the prescribed cardinality. When a forbidden progression has six included points, its seventh point is excluded. At an exact row-size bound the remaining sites are forced in or out. Any contradiction implies the current partial choice has no completion. The search returns an error if it finds a witness to any exclusion.

## The column-size bounds

Write \(Y_x=\{y:x+49y\in A\}\), \(n_x=|Y_x|\), for each base residue \(0\le x<49\). All sizes are at most six. Base residues split into seven low rows, each of which gives a copy of the cyclic group of order 49 upstairs. For each low row \(i\), list its column sizes in nonincreasing order as \(f_i(1),\ldots,f_i(7)\).

Every transverse seven-term progression \(e\) in the base group satisfies \(\sum_{x\in e} n_x\le36\). To see this, choose integral representatives \(a+jd\) for it, put \(x_j=(a+jd)\bmod49\), and correct the upper column by the carry \(b_j=\lfloor(a+jd)/49\rfloor\bmod7\). No line \(y=sj+t\) can lie in the corrected columns \(Y_{x_j}-b_j\), since it would give a cyclic seven-term progression upstairs. The vertical columns are also incomplete.

Here is a self-contained proof that any subset of \(\mathbb F_7^2\) containing no affine line has size at most 36. Its complement \(B\) meets every line. Translate so \(0\in B\). The polynomial \(\prod_{b\in B\setminus\{0\}}(1-b\cdot v)\) is one at \(v=0\) and vanishes at every nonzero \(v\) because \(b\cdot v=1\) defines a line. Its unique reduced representative with both variable degrees below seven is \((1-X^6)(1-Y^6)\). Reduction using \(X^7=X\) and \(Y^7=Y\) does not raise total degree, so \(|B|-1\ge12\).

Choose \(1\le u_i\le6\) in each low row. In the base group take its \(u_i\) largest columns. Whenever this positive ordered profile cannot be seven-term-progression-free modulo 49, its selected columns contain a transverse progression. It must be transverse because only six columns at most were chosen from each row. It follows that
\[
\sum_{i=0}^6 f_i(u_i)\le36.
\]
This holds for all choices whose sum is 33, for forbidden positive multisets of size 32, and for the 35 additional excluded multisets.

The program `profiles.cpp` tries every multiset of seven possible sorted row types with total size at least 225. Each low row with a missing cell has at most 36 points directly. For a positive row, the local results above give its admissible sizes and exclude the listed impossible multisets. Permuting the seven rows is valid at this step because the tests apply to every permutation of every forbidden multiset. For sum 33 the program uses the recurrence \(D_{i,s}=\max_{1\le j\le6}(D_{i-1,s-j}+f_i(j))\) with \(D_{0,0}=0\). It checks the remaining forbidden profiles directly with an upper bound from the same recurrence. Of 338,323,689 multisets, 145,185 pass the sum-33 test, and 28 pass every test.

All 28 fit a single template with at most three deleted points. Four rows have sizes at most \((6,6,6,6,6,6,0)\) coordinatewise, and three have sizes at most \((4,4,4,4,4,4,4)\). The template contains 228 points. The verifier asserts coordinatewise domination and the total number of deletions for every survivor.

## The remaining four dense rows

Each dense low row misses exactly one base cell. Choose a transverse base progression that avoids those four missing cells. The seven upper columns then have sizes six in the dense rows and four in the remaining rows.

The affine group of the seven residue classes gives two orbits for the choice of the four dense rows. Every such affine transformation lifts to the cyclic group modulo 343. For each representative, enumerate every corrected seven-column affine plane of the template sizes that contains no line. Each size-six column has one missing digit, and each size-four column has three. A shear and a translation move the first two missing digits to zero. The other two missing digits have seven choices each. The three smaller columns have 35 possible triples of holes each. For each such choice, the program explicitly checks that the holes meet the 49 nonvertical lines; every vertical line already has a hole.

For a nonempty column define its centroid in \(\mathbb F_7\) as the sum of its elements divided by their number. The vectors formed by seven centroids and one constant coordinate span a linear space over \(\mathbb F_7\). The calculation includes the shear and translation directions used in normalization. The representatives have 392 and 360 normalized valid planes, respectively. In each case the span has rank seven, giving a necessary affine relation on the seven centroids.

Finally `centers.cpp` chooses the four missing base cells in the template. The first two may have middle base digit zero by an invertible affine transformation modulo 49 that itself lifts modulo 343. The remaining two have 49 possibilities. There are 45 occupied template cells. To cover up to three further defects, enumerate all triples of them. A smaller set of defects can be extended arbitrarily to such a triple. Use only those transverse progressions that avoid the four template gaps and all three designated cells. For those progressions the column sizes remain exactly as prescribed. If a global column has centroid \(z_{x_j}\), its centroid in the corrected plane is \(z_{x_j}-b_j\). The columns may be indexed by \(x_j\bmod7\), an invertible affine function of \(j\) which preserves the family of all affine lines. Gaussian elimination over \(\mathbb F_7\) finds every one of the \(2\cdot49\binom{45}{3}=1,390,620\) resulting systems inconsistent. This rules out every set of at least 225 points.
