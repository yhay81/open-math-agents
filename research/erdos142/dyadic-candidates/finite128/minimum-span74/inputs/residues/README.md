# Six points are required in every residue class modulo five

Any 74-element subset of \([1,128]\) containing no proper five-term arithmetic progression has at least six elements in every residue class modulo five. If its size is \(m\ge74\), each residue contains at least \(m-68\) elements: delete \(m-74\) points preferentially from the residue being tested, then apply the 74-point result. The statement allows a 74-point set with all five residues meeting the threshold. The 73-point positive controls have independently verified realizations.

Each stage uses one CPU, C++20, no external input and no previously tabulated extremal values. Independent logs accompany the four standalone programs. Run them in order using

~~~sh
for stage in upto4 long5 short5_shapes short5_final; do
  c++ -O3 -std=c++20 "$stage.cpp" -o "$stage" && "./$stage" || exit 1
done
~~~

## Complete class sizes

Use coordinates 0 through 127. The widths modulo five are 26,26,26,25,25. Reflection interchanges 0 with 2 and 3 with 4, fixing 1. Within each class the programs generate masks by enumerating all hole masks of the required size and checking every internal positive common difference. In particular no size-19 pattern is possible in either width, so all five occupancies are at most 18.

If one tested residue is sparse with size \(s\le5\), the four other sizes are \(18-d_i\) with nonnegative deficits of sum \(s-2\). Sizes zero and one are impossible by the total. Four stages cover all distributions up to reflection.

| stage | distributions | direct or fallback dense triples tested |
|---|---:|---:|
| `upto4` | 45 for \(s=2,3,4\), all three representative residues | 389,756,020 |
| `long5` | 40 for \(s=5\) in a long residue | 1,258,912,600 |
| `short5_shapes` | 14 for \(s=5\) in a short residue | 520,636,100 |
| `short5_final` | 6 remaining short-residue distributions | 214,415,240 after the screening below |

In the final six cases the three long sizes and the other short size are permutations on the long side of either \((18,18,17;16)\) or \((18,17,17;17)\). The preceding 14 cases are exactly the complement among the 20 deficit distributions. 

## Direct join

Every progression with difference indivisible by five meets each residue once. Order the four dense classes by their numbers of admissible masks. Once three dense masks are fixed, each sparse site \(y\) forbids an exact mask \(F_y\) in the last dense class: its entries complete progressions with \(y\) and three selected sites. The direct search enumerates \(s\) sparse sites, rejecting unions of their \(F_y\) too large for the holes in the last class. It checks that some admissible last-class pattern avoids the union. For \(s=5\) it additionally checks that the five sparse sites are not themselves a progression. The four-bit lookup tables produce the same unions by splitting the third mask into disjoint groups of bits.

## Screening the last six cases

Fix the first two dense masks. For a prospective collection of sparse sites, add a bipartite edge between the two remaining dense classes for each progression whose first three assigned sites have already been chosen. An admissible pair of remaining masks avoids every edge. Thus, if a greedy matching in either direction, or the augmenting-path matching, exhibits more disjoint edges than the total number of holes available in the two classes, the prospective sparse collection is impossible.

For a dense class and a forbidden mask \(F\), precompute the intersection of all admissible dense masks disjoint from \(F\). An all-ones sentinel (outside every actual pattern) marks an empty family. If a site has a neighborhood that cannot all be forbidden on the opposite side, that site must be absent. Conversely, a site in the intersection of all currently possible patterns must be present, so all its neighbors must be absent. The program repeats these necessary implications at most four times. It rejects only after proving one of the two pattern families empty.

This screening tests partial sparse choices by depth-first search. If any full choice survives or the screen reaches its 7,000-node budget, the program runs the complete direct join for the fixed pair. Otherwise no sparse choice is possible. Of the **942,030** dense pairs, the screen excludes **923,498**. The last 18,532 pairs reach the direct join. The final stage reproduces the balanced 73-point positive control with sizes \((18,16,18,5,16)\) before testing its six target cases. The first hard case also failed a separate direct join over all 843,453,000 dense triples.
