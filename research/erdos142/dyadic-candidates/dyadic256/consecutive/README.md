# Consecutive seven-term interval extremizers

For positive-difference seven-term progressions in [0,N−1], the exact values and numbers of maximum sets are

| N | 128 | 129 | 130 | 131 | 132 | 133 | 134 | 135 | 136 | 137 | 138 | 139 | 140 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| maximum | 98 | 99 | 100 | 101 | 102 | 102 | 103 | 104 | 105 | 106 | 107 | 108 | 108 |
| number of maximizers | 5,120 | 2,048 | 768 | 256 | 64 | 448 | 192 | 80 | 32 | 12 | 4 | 1 | undetermined here |

The unique extremizer at N=139 consists of the integers below 139 whose lowest two base-seven digits both lie in {0,1,2,3,4,5}.

To replay the self-contained verifier, use GCC or Clang with an unsigned 128-bit integer type.

```sh
c++ -O3 -std=c++20 check.cpp -o check
./check
```

First the verifier computes all 64-site ranks and the exact 128-site families of sizes 97 and 98 by a half-interval search. Reflection supplies the opposite half orientation. Every one-point augmentation of a size-98 mask is tested, proving that 98 is the maximum. The standalone 128-and-256 package documents the half-interval search in greater detail.

At length N=128+t, retain every free subset with size 98+t or 97+t. On appending the new site, the higher family can only grow from the previous higher family by taking the site. The lower family can grow from the previous lower family by taking the site, or inherit a previous higher-family set unchanged. A new progression would have the appended site as its final point, so it suffices to test exactly those progressions. These two updates give exact counts by induction. At N=140 neither of the tracked sizes is attainable, and the 108-point witness from length 139 proves the stated equality.
