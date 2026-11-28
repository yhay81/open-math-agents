# Affine symmetries of five-term-progression-free integer sets on 128 sites

Let A be a subset of the integer interval [0,127] containing no ordinary five-term arithmetic progression of positive difference. Regard the same positions as residues modulo 128 when considering symmetries. If A has any nonidentity affine symmetry x ↦ ux+v, with u odd, then |A| ≤ 73. This is sharp. With bits numbered from one, the integer mask `636648387719467655216712896068928633822` gives 73 points whose zero-based sites are invariant under x ↦ −x. The proof below covers ordinary integer progressions; the symmetry group acts on the cyclic positions.

## Reproduction

~~~sh
c++ -O3 -std=c++20 involutions.cpp -o involutions
c++ -O3 -std=c++20 one_parity.cpp -o one_parity
python3 check.py
~~~

Use a C++20 compiler with unsigned 128-bit integers and Python 3. The programs use one CPU and derive every finite-rank bound internally. The Python driver checks five solver-generated positive controls and the 73-point benchmark directly against all 1,984 progressions.

## Reduction to involutions

The affine group of Z/128 has 128 × 64 = 8,192 elements, so every nontrivial subgroup contains a nonidentity involution. Its multiplier and displacement satisfy u² = 1 and (u+1)v = 0 modulo 128. The only possible multipliers are 1, 63, 65 and 127. This follows by taking the two-adic valuations of the consecutive even numbers u−1 and u+1, one of which has valuation one, or by checking the 64 odd residues.

| Multiplier | Possible displacement | Action |
|---:|---|---|
| 1 | 64 | Half-turn |
| 127 | Any | Cyclic reflection |
| 63 | Even | Reflection about v on even sites and about v+64 on odd sites |
| 65 | 0 or 64 | One parity fixed pointwise and the other repeated at displacement 64 |

Any invariant set of size at least 74 contains an invariant 74-point subset. Choose at most 37 full pairs, taking as many as possible, then fill the remaining sites from fixed points. Thus it suffices to exclude the exact size 74.

## Paired cases

For multipliers 1, 63 and 127 the nonidentity involutions have zero or two fixed sites. A 74-point set uses both fixed sites or neither. The interval reversal x ↦ 127−x conjugates (u,v) to (u,u−1−v) and preserves ordinary progression-freeness. The half-turn gives one case, ordinary cyclic reflections give 97 including fixed-site decisions, and multiplier 63 gives 64 including those decisions. The solver splits the pairs into two groups of at most 32. If q pairs are required, one group must contain at least ⌈q/2⌉. It tries both choices, enumerates that group, and interprets every projected progression as a forbidden subset of the other group. Singleton and pair restrictions are propagated as the search chooses more sites. A proper coloring of the compatibility graph bounds the number of further sites. Local ranks of up to 16 pair variables are independently computed by removing each member of a contained forbidden subset in turn.

## One parity completely free

The two involutions with multiplier 65 are conjugate by ordinary interval reversal. Take v = 64, so the even sites are paired by displacement 64 and the odd sites are unconstrained. On the even sites, compressed to integers 0 through 63, the mask therefore consists of two copies of a 32-bit word. Neither parity can supply more than 44 sites. The verifier rules out a 23-point progression-free set in a 32-site interval by direct recursion, and partitions 64 consecutive sites into two 32-site pieces. It follows that the repeated word must have at least 15 set bits. Applying the original within-parity progression constraints to the two copies gives the following exhaustive counts.

| Occupied even sites | Admissible 32-bit words |
|---:|---:|
| 30 | 5,167,734 |
| 32 | 571,055 |
| 34 | 20,912 |
| 36 | 181 |

For each of these 5,759,882 words, the 64 odd sites are entirely free subject to the original progressions and target size. Every progression meeting the odd sites gives a residual forbidden subset when all its even sites are present. The same compatibility-graph search enumerates the possible odd choices. Its four 16-site rank bounds are computed within the ordinary odd parity. There are no time or node cutoffs.
