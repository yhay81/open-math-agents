# Consecutive halves at 74 points on the 128-site interval

Let A be a subset of [1,128] containing no ordinary, nonconstant 5-term arithmetic progression, with m = |A| ≥ 74. Each of [1,64] and [65,128] then contains between m−40 and 40 points of A. In particular, a hypothetical 74-point set must have between 34 and 40 sites in each half. The maximum unrestricted cardinality among sets with at least 41 points in one half is exactly 73.

Three explicit 73-point examples, separately checked in ordinary Python, have 41, 42, and 43 points in the first half. The 41-point and higher tests for the upper bound examine all 891,908, 40,043, 1,152 and 16 masks respectively. No external rank table or previously established occupancy restriction is a premise of the published verifier.

## Replay

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify 44
./verify 43
./verify 42
./verify 41
python3 check.py
~~~

A C++20 compiler with unsigned 128-bit integers and Python 3 suffice. The runs use one CPU. The 41-point case has the largest search.

## Exhaustiveness

It suffices to treat the first half by reflection. Every larger set with at least 41 sites in one half could be reduced to 74 while keeping at least 41 of those sites.

The verifier certifies upper-rank hints for interval lengths 1 through 75 by induction. Increasing a previous upper bound by one is automatic. To keep the same upper bound at length n, it tests whether a set of one point more exists. Such a set would have to contain both endpoints since deleting either endpoint leaves an interval of length n−1. During the complete scan, selecting a site that finishes four successive terms blocks the next term. Already certified shorter intervals, available-site cardinality, and exact ranks of 16-site chunks bound any continuation. The reference hints therefore supply input targets with a local proof rather than externally assumed ranks. For lengths exceeding 75, the only upper bounds used are sums of already established bounds on shorter intervals. In particular the 32-site cap of 22 caps each 64-site half at 44.

The same forward scan generates every left mask of the prescribed cardinality. Once the left side is fixed, a row meeting the right half becomes relevant exactly when all of its left sites are occupied. A row with one right site rules out that site. For a row with at least two right sites, choosing its penultimate site blocks its last site whenever all previous right sites of the row are occupied. Thus processing the right positions in increasing order checks every progression. Right-prefix upper bounds also account for every left suffix contiguous with that prefix.

As an additional upper bound, split the interval into its five residue classes. In each class hold the left mask fixed and allow a subset of the available right sites. To compute its maximum size, pick any completed forbidden progression and try all ways to drop one of its unfixed sites. If there is no completed progression, all the available sites are allowed. These finite subset recurrences give a separate upper bound in each of the five classes, and their sum bounds the whole right side. The code imposes no lower bound on a residue class or on either parity.
