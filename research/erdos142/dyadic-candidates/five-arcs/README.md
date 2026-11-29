# Five arbitrary arcs on finite translated grids

Suppose B is the union of up to five open arcs in the unit circle and its locally integrable energy satisfies the [four-term curvature inequality](../four-arbitrary-arcs/README.md). On the 144-grid every translated sample has at most 81 sites in B. Consequently |B|≤9/16. The interval [5/9,9/16] brackets the optimum with five arcs, since a two-arc board attains the lower endpoint. Moreover, if every component has length greater than 1/72 then |B|≤5/9.

## The finite classification

Write n=36, 72 or 144 and choose exactly 5n/9+1 sampled sites, consecutively within their assigned pieces. The four-piece case is covered by the linked four-arc calculation. Among five-piece diagrams the following are the only ones unexcluded, up to rotation and reflection. A pair denotes a retained length followed by a gap.

- Split a nonsingleton length of the four-piece diagram (1,0), (n/3−1,0), (1,2n/9−1), (2n/9,2n/9) into two positive lengths with zero gap between them.
- Set h=n/9. Use (1,0), (n/6,0), (n/6,2h), (h,0), (h,2h−1), or (1,0), (n/6,0), (n/6,2h−1), (h+1,0), (h−1,2h).

Every one of these diagrams has a singleton piece. All have exactly two positive gaps and the merged occupied runs have lengths n/3+1 and 2n/9. There cannot be one additional occupied site. Indeed, trim to 5n/9+2, then remove a boundary site of any merged occupied run. If there are at least three such runs, removing a site from a nonsingleton preserves their number. If all were singletons the total would be at most five. One run also fails. With two runs a singleton can be removed altogether. For two nonsingletons, trimming either run must produce the same unordered pair. This requires equal initial lengths, whereas the two final lengths differ by more than one.

The mean occupation of the translated n-grid is n|B|. This yields the bound from n=144. If all five true arcs have length greater than 2/n then each retains at least two sites at every phase. A sample exceeding density 5/9 could then be trimmed to the threshold while keeping two sites per piece. The listed diagrams rule this out.

## Reproduction

Run `python3 verify.py` next to the archive and the sibling four-arc directory. The checker rebuilds all diagrams at n=18 and all possible finer diagrams by lifting the two parities. A parity that retains at least the coarse threshold must have four or five occupied pieces. It has at most two sites above threshold, since each of the five fine runs has parity imbalance at most one. Every choice of endpoint trimming, including deletion of an entire piece, must give an unexcluded coarse diagram. Conversely every candidate can be obtained by restoring up to two sites to a coarse diagram, lifting its endpoints by zero or one fine step, and inserting a singleton of the opposite parity if exactly four coarse pieces are occupied. The final parity test discards inherited exclusions. An independent enumeration of all 1,878,732 five-piece diagrams on the 36-grid gave exactly the same 3,979 candidates.

The integer certificates either balance progressions and contradict strict derivative order, or give a positive combination of value, derivative and tangent inequalities with zero left side and at least one strict row. The analytic justification of those rows is in the sibling proof. The verification of these finite statements does not require a numerical solver. [Integer checker](verify.py) · [Certificates](certificates.zip) · [Verified counts](verification.txt)
