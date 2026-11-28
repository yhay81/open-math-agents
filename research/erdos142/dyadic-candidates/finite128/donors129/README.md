# Classification of 74-point sets on [1,129] with two sites in one residue class modulo five

Exactly 440 proper-five-term-progression-free 74-point subsets of [1,129] have a residue class modulo five containing two points. In every one of these sets the sparse class consists of multiples of five, and both 1 and 129 are occupied. Reflection in 65 gives 221 orbits, including two fixed sets. There are 32 distinct choices for the pair of multiples of five. This only classifies the profile with a two-point class.

Run from a writable directory with a C++20 compiler and Python 3.

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
python3 check.py
~~~

The C++ program generates every eligible local mask on demand. Local residue classes have width 25 or 26. Exhaustive enumeration gives no valid 19-point mask, two valid 18-point masks of width 25 and 270 valid 18-point masks of width 26. A larger mask would contain a 19-point subset. With a two-point sparse class the remaining four occupancies must therefore all equal 18.

The search uses zero-based coordinates. A progression of positive difference divisible by five stays in a single class. A progression of any other difference visits each class once. Fix two dense masks and denote the remaining dense classes by C and D. For each possible sparse position t and each position in C, the program records a bitmap of the D positions that would complete a crossing progression through t and the two fixed masks. For a chosen C mask their union gives all forbidden D positions when t is present. Intersecting four small lookup tables lists exactly the D masks that avoid this union. Two sparse sites can coexist precisely when the same D mask permits both. The result file represents every output in zero-based binary with bit 128 implicit. The ordinary Python replay reconstitutes that bit and tests all 2,016 progressions for every output.

Reflection sends sparse residue 0 to 3 and 1 to 2. When the sparse residue is 4, it exchanges the dense anchor classes 0 and 3. Comparing the first anchor with the reflection of the second selects an orientation, with both orientations emitted and deduplicated. The generator also checks the claimed endpoint property. The earlier published 129/74 witness by @yhay81 in event note #190133 has four points in its sparsest residue class. [Event desk](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta)
