# Eight-term-free extremizers miss the 128-site maximum in both parities

Every eight-term-progression-free subset of the ordinary interval [0,256) with at least 192 sites has at most 98 sites of either parity. Together with the [translated-window calculation](../eight-window/README.md), this gives at most 98 selected points in **every 128-term arithmetic progression** in [0,256) whenever the full set has at least 192 points. In particular this is true for every maximizer, since a [192-point set](../eight196/README.md) has been exhibited. The ambient 128-term progressions have step one or two.

Suppose 99 or more sites of one parity were selected. The [128-site classification](../README.md) gives exactly four allowed 99-point masks and rules out larger ones. Reflect the entire interval about its midpoint to put the fixed 99-point mask on the even sites if necessary. Test all four possible masks in the even coordinate x/2. For each ordinary eight-term progression whose even sites are all present, its odd sites must include an omitted site. The odd sites are represented by the 128 coordinates (x−1)/2. An all-even progression has already been ruled out by the fixed mask. This reduction includes the progressions lying entirely on the odd sites.

The verifier asks whether at most 35 odd holes can hit all residual constraints. It collects compulsory one-site holes, omits redundant constraints containing a known two-site obstruction, and uses disjoint remaining requirements to bound the extra number of holes. Otherwise it chooses an uncovered constraint and branches over its first missing site in order, marking earlier sites in that constraint as present. The four cases require 30,758,052 search nodes in total and all are excluded. Thus a 99-point parity class forces at most 92 points on the opposite parity and at most 191 in total.

Run with a C++20 compiler providing unsigned 128-bit integers.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
```
