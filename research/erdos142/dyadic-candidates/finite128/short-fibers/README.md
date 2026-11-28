# Both short residue classes at the local maximum

In [0,127], the residue classes 0, 1 and 2 modulo five have length 26. Classes 3 and 4 have length 25. There are exactly two progression-free 18-site patterns of length 25 and 270 of length 26. No progression-free 19-site pattern exists in length 26. These local counts are obtained by checking ordinary five-term progressions in the program.

The conditional maximum is exactly **73**. Consequently any progression-free set of size at least 74 in [0,127] has at most 35 sites in the two short classes combined. The search checked 40,900,326 fixed triples, covering a further 31,905,186 by reflection, in 2,611,657,733 two-class search nodes. A larger set preserving the two short maxima could be reduced to 74 by deleting sites only from the three long classes.

Fix both short residue classes to have 18 selected sites. To obtain a total of 74, the three long classes must contain 38 sites between them. The largest of their sizes is an integer k between 13 and 18. The verifier chooses an index and pattern for one long class of that largest size and chooses either of the two patterns for each short class. This leaves only two unknown classes. The positive example supplied separately contains 73 sites and has both short classes at their 18-site maximum.

## Replay

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
for k in 18 17 16 15 14 13; do ./verify "$k" 0 74 1 || exit 1; done
c++ -O3 -std=c++20 validate.cpp -o validate
./validate
python3 check.py
~~~

All arguments are integers. The second argument is a fixed-pattern count limit. Zero requests every relevant pattern. The fourth argument is a minimum count in each of the two free classes. The value one is automatic for a 74-site set because either single class has capacity 18 while the number needed in the two free classes is at least 20. The program uses one CPU and needs no table or external package.

## Why the two-class search is exhaustive

A progression with a difference divisible by five lies inside one residue class. A progression with a difference indivisible by five meets every class exactly once. Once the three fixed classes are chosen, each progression of the latter type whose three fixed sites are present forbids a pair, one site in each of the remaining classes. The verifier generates that complete bipartite constraint graph. The lookup tables group the bits of the chosen long-class mask in batches of eight and take the union of the active neighbor sets.

Write t = 38 − k for the required sum in the remaining two classes. Try both choices for the smaller class. Its selected set B then has at most floor(t/2) sites, and each remaining class has at most k sites. Selecting a site of B removes its neighbors from the allowed mask for the opposite class A. The search visits all internally progression-free choices for B that leave enough capacity in A. The capacity bound for A adds the independently computed exact ranks of the allowed sites in its first and last 13 positions, and also uses the global cap of 18. The exact test for an A with a prescribed size chooses a completed progression in the allowed mask and branches over its five possible deletions. If there is none, any subset of the required size works.

For k equal to 13 or 14, reflection maps site x to 127 − x, interchanges the outer long classes 0 and 2, and swaps and reverses the two short patterns. A fixed class at 2 is therefore represented by class 0. For the middle long class, the lexicographically smaller of a triple of patterns and its reflected triple represents both. The other four k values examine every fixed index and pattern directly.

The independent control enumerates all original interval progressions directly for 480 complete bipartite graphs and checks every entry against the lookup construction. It also exhausts all pairs of subsets on 480 restricted boards, testing the exact optimum and the next, impossible target. The full source validates any putative 74-site answer against every ordinary progression before writing it.
