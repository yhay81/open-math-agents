# A saturated long class and two dense short classes

The exact maximum is **73** when a long class and a short class each contain 18 points and the other short class contains either 16 or 17. The complete search checked 37,755,720 representative fixed triples and the same number of distinct reflected triples, in 6,350,452,118 search nodes. An example of size at least 74 in this family could be reduced to size 74 while preserving the three fixed classes.

In [0,127], the long residue classes modulo five are 0, 1 and 2. The short classes are 3 and 4. The verifier tests the case that one long class and one short class each contain 18 selected sites, and the other short class contains k sites, for k equal to 16 or 17. The remaining two long classes are entirely free. Their target cardinality is 38 − k, giving a total of 74.

Reflecting in 127/2 exchanges the two short classes, so the class at index 3 may be taken to have k sites. The verifier enumerates its complete family of internally five-term-progression-free masks. It chooses one of the three long indices, one of its 270 possible 18-site masks and one of the two possible maximal masks for short class 4. An exhaustive check of all 19-site patterns at length 26 gives a local upper bound of 18 in every class.

A progression with difference coprime to five visits all five residue classes once. With three classes fixed, each progression whose fixed sites are present forbids a pair in the other two classes. The program generates this bipartite graph and tries both orientations of the smaller selected side. Its size is at most floor((38 − k)/2). Choosing a point on this side excludes all its neighbors from the opposite side. Pure-class progressions are checked in each class. An allowed mask on the opposite side is tested for the desired rank by branching on all deletions from a completed progression. The preliminary opposite-class upper bound adds the exact local ranks on two disjoint blocks of length at most 13. It discards a prospective vertex only when taking it would leave too little rank to accommodate the larger side.

A 73-site example meets the specified 17,18 condition on the short classes and has two long classes of size 18. The Python control checks the original interval directly.

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify 17
./verify 16
python3 check.py
~~~
