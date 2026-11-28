# Each parity projection of a 74-point candidate is asymmetric

Let A be a subset of [0,127] with at least 74 points and no ordinary five-term arithmetic progression of positive difference. For each p in {0,1}, form Fₚ = {j ∈ [0,63] : 2j+p ∈ A}. As a subset of Z/64, each individual Fₚ has trivial dihedral stabilizer. A symmetry on one side is impossible even if the other 64 sites are completely free. The threshold 74 is sharp. The explicit 73-point witness checked below has a cyclic reflection on both of its projections.

## Replay

The only preliminary bound is that either parity of a 74-point candidate contains between 34 and 40 points. A copy of its self-contained certificate is supplied. All programs use one CPU.

~~~sh
c++ -O3 -std=c++20 parity_bound.cpp -o parity_bound
./parity_bound 44 70
./parity_bound 44 74
./parity_bound 43 74
./parity_bound 42 74
./parity_bound 41 74
c++ -O3 -std=c++20 verify.cpp -o verify
python3 check.py
~~~

The first parity-bound invocation supplies a 70-point positive control. The next four rule out a 74-point set with any parity occupancy from 41 to 44. The certificate generates the length-32 masks itself and checks that 23 points are impossible in a 32-site interval, so larger parity occupancies are also excluded.

For the new claim, ordinary interval reflection interchanges even and odd sites and sends their compressed coordinates j to 63−j. It suffices to test every cyclic reflection of the even side. For each map j ↦ c−j modulo 64, enumerate all unions of complete pairs and chosen fixed sites in the required occupancy range. Odd c has no fixed sites. Even c has two and gives four possible decisions. Forbidden progressions contained in the fixed parity are imposed during enumeration. This gives 8,597,059 candidate masks counted across 160 cases. The 64 odd sites remain free except for the original five-term-progression restrictions. The completion search required 1,190,965,975 nodes, with no cutoffs.

For this completion step, every progression whose even sites are all present induces a forbidden subset of odd sites. The search propagates singleton and pair restrictions and colors the compatibility graph for an upper bound. It also computes exact local ranks within the five modulo-five classes, fixing only the even sites and using the available odd sites; there is no assumed minimum occupancy in those classes. If a color meets only certain residues, it can contribute at most one point outside any constrained group of residues, and within that group the sum of local ranks supplies the complementary bound.

Every nonidentity subgroup of cyclic rotations on 64 positions contains the half-turn by 32. This additional case has 20,912 admissible repeated masks of size 34 and 181 of size 36 in the relevant range. For sets larger than 74, retain the whole parity that supposedly has symmetry and discard points of the other parity until 74 remain. The parity upper bound 40 makes this possible.

The data table records each reflected case independently. The standard Python checker can also be run with `--counts-only` to verify its totals and the 73-point positive witness without repeating the C++ searches.
