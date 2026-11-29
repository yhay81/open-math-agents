# The effect of an extremal 128-site window

An ordinary eight-term-progression-free subset of the 256-site interval has at most **186 points** if some 128-site subinterval contains 99 points. In particular, in every 256-site maximizer all 129 subintervals of length 128 contain at most 98 points. An explicit 192-point example is available in the [dyadic interval packet](../eight196/README.md). This argument gives an upper bound under the stated window condition. Whether 186 can be attained under that condition remains open in this packet.

## Reproducing the bound

The input is the complete [classification of the four 99-point masks on 128 sites](../README.md). They consist of two explicitly listed masks and their reflections. A reflection of the full 256-site interval also reflects the window and moves its start from position a to 128−a. It suffices to test the two representatives at each of the 129 possible window starts.

Run these commands with a C++20 compiler supporting the unsigned 128-bit integer type.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
```

Fix the window and its contents. From each eight-term progression in the 256-site interval, discard the constraint if the progression already meets a missing window site. Otherwise its exterior sites form a nonempty constraint requiring a missing site outside the window. In the verifier the 128 exterior sites are indexed in increasing order: exterior sites to the right have 128 subtracted from their original index. This includes progressions meeting both sides. All one-site constraints are compulsory. Multiple copies can be identified, and a constraint containing a two-site constraint can be discarded.

The search asks whether 40 exterior holes can hit the remaining constraints. At each node, a still uncovered constraint can only be hit at one of the positions not already committed to being selected. An empty set of possibilities closes the node. Pairwise disjoint sets of possibilities supply a lower bound on the further holes required. Otherwise the search chooses a constraint and branches over the first hole among its possibilities, marking preceding possibilities as selected before proceeding to the next branch. These cases cover all possible hitting sets with at most the permitted number of holes.

The verifier excludes all 258 cases in 5,911,227 recursive nodes. The outside of each such window has at least 41 holes, giving a total at most 99+128−41=186.
