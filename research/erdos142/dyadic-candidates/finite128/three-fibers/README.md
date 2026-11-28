# Saturating any three residue classes modulo five

Among ordinary five-term-progression-free subsets of [0,127] having at least three residue classes of size 18 modulo five, the largest size is **73**. Thus a set of size at least 74 can have at most two classes of size 18. Bit indices in the 73-site positive control were converted to coordinates 1 through 128 in the supplied text file.

The verifier enumerates the local 18-site masks on each interval of width 25 or 26, with 2 and 270 patterns respectively. It checks that width 26 admits no 19-site mask, so none of the five classes can exceed 18. Choose any three saturated classes and fix their masks. A size-74 solution must have precisely 20 further sites on the other two classes. Larger solutions can be reduced to 74 while keeping the three fixed classes intact.

Every progression whose difference is divisible by five lies in one class. Every other progression visits all five classes once. When its three specified sites belong to the fixed patterns, its remaining pair of sites is forbidden. This gives a bipartite graph on the two free classes. The program tries each orientation for the smaller of the two selected sides. That side has at most ten sites. Adding a vertex deletes all its neighbors from the other side. To decide whether enough sites remain on that side without an internal progression, the checker selects a completed progression and tries all five possible deletions. A preliminary upper bound splits the mask into two blocks of 13 and adds their exact ranks. A vertex can be discarded early if taking it leaves less than ten sites of possible rank on the opposite side. This procedure tests all two-class completions with 20 sites and uses no external finite ranks or occupancy constraints.

The three runs distinguish one, two or three long classes among the fixed ones. In the third case only the lexicographically smaller of an ordered triple and its reflection is tested. Reflection swaps the two outer long classes and reverses every class word. The number of fixed triples, including untested reflected images, is 3,240, 874,800 and 19,683,000 respectively. A direct Python scan confirms the 73-site lower bound on all 1,984 positive-difference progressions.

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
for k in 1 2 3; do ./verify "$k" || exit 1; done
python3 check.py
~~~
