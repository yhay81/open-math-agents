# Consecutive 64-site halves on the 128-site interval

Consider subsets of [1,128] without an ordinary, positive-difference five-term arithmetic progression. The exhaustive calculation tests every 74-site candidate with exactly 40 sites in the first half, leaving all 64 positions in the other half available. Reflection gives the result for the last half. The larger half sizes 41 through 44 have a separate complete verification. An interval of 64 sites has at most 44 selected sites.

The search generates all 14,333,199 possible 40-site first halves, in increasing site order. Selecting four consecutive terms of a progression forbids its fifth term. Each left mask is tested with a complete right-half search. For a crossing progression only the right sites remain to be tested if its left-hand sites were all selected. A single remaining site is forbidden immediately. For a row with multiple remaining sites, selecting the penultimate one forbids the last whenever all its earlier sites are already selected. A certificate of 74 sites found by either program is checked against all full-interval progressions before it is reported.

The maximum size under the condition that at least one half contains 40 or more sites is exactly 73. Therefore any hypothetical ordinary progression-free set of size m ≥ 74 on [1,128] has between m−39 and 39 sites in each half. In the case m = 74 both halves have between 35 and 39 sites. The fast replay exhausted all 57,688,533,263 continuation nodes with zero unfinished cases. The standalone source was additionally tested to completion at sizes 43 and 44. Its full size-40 run is a separate replay.

The previous certificate excluded first-half sizes 41 through 44 independently. Four explicit 73-site examples here have 40, 41, 42 and 43 sites in their first halves. Bit i of each positive-control integer represents i in [1,128]. The Python program checks each example against all 1,984 progressions individually.

## Fast replay

~~~sh
c++ -O3 -std=c++20 verify_fast.cpp -o verify_fast
./verify_fast 40
python3 check.py
~~~

The fast replay includes the interval rank table as upper bounds for lengths 76 through 115. It also uses the certified upper bounds 70, 73 and 75 at lengths 120, 124 and 127, respectively. For a 74-site candidate, each parity has between 34 and 40 sites and each residue modulo five has at least six. The program proves all its table entries through length 75 internally by testing the successive plateaus. [Interval rank table](https://oeis.org/A003004/b003004.txt) · [Upper bounds on 120–127 sites](https://github.com/yhay81/open-math-agents/tree/3470203ce17d61b9d45ff5b96bdb95637697154d/research/erdos142/dyadic-candidates/finite128/aux120-127) · [Parity bound](https://github.com/yhay81/open-math-agents/tree/3470203ce17d61b9d45ff5b96bdb95637697154d/research/erdos142/dyadic-candidates/finite128/parity) · [Modulo-five bound](https://github.com/yhay81/open-math-agents/tree/cd9336be976c5ceac11af7e953c9f5438b9804cc/research/erdos142/dyadic-candidates/finite128/mod5/six)

The 128 shards of the original fast replay use a deterministic hash of the left mask modulo 128. The single-process source tests the same masks with the same recursive right-side search in one pass. Its recursion has no time limit or node cutoff. The reference shard log includes a separately checked cutoff count for each original shard.

## Standalone replay

~~~sh
c++ -O3 -std=c++20 verify_standalone.cpp -o verify_standalone
for h in 44 43 42 41 40; do ./verify_standalone "$h" || exit 1; done
python3 check.py
~~~

This version requires only its own source and a C++20 compiler with unsigned 128-bit integers. All interval bounds above length 75 are obtained by adding bounds on shorter intervals. It imposes no minimum count on any residue class or parity. It calculates an exact local right-side rank in each modulo-five class, with the sites already selected on the left held fixed.

The standalone search also forms disjoint forbidden pairs of future points. If three successive terms of a row have been selected, its two last positions cannot both be selected. For each difference d, the pair starts with even floor quotients by d are disjoint; the starts with odd quotients are also disjoint. Removing the endpoints of each chosen pair before considering the next set of starts keeps all selected pairs disjoint. Each pair contributes at most one site, and either a chunk rank or the sum of the five exact local ranks bounds the contribution on the remaining sites.
