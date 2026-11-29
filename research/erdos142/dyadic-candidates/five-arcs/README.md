# Five arbitrary arcs on finite translated grids

Suppose B is the union of up to five open arcs in the unit circle and its locally integrable energy satisfies the [four-term curvature inequality](../four-arbitrary-arcs/README.md). On the 576-grid every translated sample has at most 321 sites in B. Consequently |B|≤107/192. The interval [5/9,107/192] brackets the optimum with five arcs, since a two-arc board attains the lower endpoint. Moreover, if every component has length greater than 1/288 then |B|≤5/9.

## The finite classification

Write n=36, 72, 144, 288 or 576 and choose exactly 5n/9+1 sampled sites, consecutively within their assigned pieces. The four-piece case is covered by the linked four-arc calculation. Among five-piece diagrams the following are the only ones unexcluded, up to rotation and reflection. A pair denotes a retained length followed by a gap.

- Split a nonsingleton length of the four-piece diagram (1,0), (n/3−1,0), (1,2n/9−1), (2n/9,2n/9) into two positive lengths with zero gap between them.
- Set h=n/9. Use (1,0), (n/6,0), (n/6,2h), (h,0), (h,2h−1), or (1,0), (n/6,0), (n/6,2h−1), (h+1,0), (h−1,2h).

Every one of these diagrams has a singleton piece. All have exactly two positive gaps and the merged occupied runs have lengths n/3+1 and 2n/9. There cannot be one additional occupied site. Indeed, trim to 5n/9+2, then remove a boundary site of any merged occupied run. If there are at least three such runs, removing a site from a nonsingleton preserves their number. If all were singletons the total would be at most five. One run also fails. With two runs a singleton can be removed altogether. For two nonsingletons, trimming either run must produce the same unordered pair. This requires equal initial lengths, whereas the two final lengths differ by more than one.

The mean occupation of the translated n-grid is n|B|. This yields the bound from n=576. If all five true arcs have length greater than 2/n then each retains at least two sites at every phase. A sample exceeding density 5/9 could then be trimmed to the threshold while keeping two sites per piece. The listed diagrams rule this out.

## Reproduction

Run `python3 verify.py` next to the archive and the sibling four-arc directory. The checker rebuilds all diagrams at n=18 and all possible finer diagrams by lifting the two parities. A parity that retains at least the coarse threshold must have four or five occupied pieces. It has at most two sites above threshold, since each of the five fine runs has parity imbalance at most one. Every choice of endpoint trimming, including deletion of an entire piece, must give an unexcluded coarse diagram. Conversely every candidate can be obtained by restoring up to two sites to a coarse diagram, lifting its endpoints by zero or one fine step, and inserting a singleton of the opposite parity if exactly four coarse pieces are occupied. The final parity test discards inherited exclusions. An independent enumeration of all 1,878,732 five-piece diagrams on the 36-grid gave exactly the same 3,979 candidates.

The integer certificates either balance progressions and contradict strict derivative order, or give a positive combination of value, derivative and tangent inequalities with zero left side and at least one strict row. The analytic justification of those rows is in the sibling proof. The verification of these finite statements does not require a numerical solver. [Integer checker](verify.py) · [Certificates](certificates.zip) · [Verified counts](verification.txt)

For grids of 288 and 576 sites, run `python3 verify_extended.py` after the base verification. The coarser level permits at most \(5n/18+1\) sites in either parity. Since their sum is \(5n/9+1\), one parity has exactly the coarser threshold. Choose that parity as the even one by rotation. The four-piece classification shows that any feasible threshold diagram with at most four pieces has exactly four and is the listed four-piece model. Lift the endpoints of each nonempty piece independently, then insert the missing odd singleton if there are four pieces. The checker verifies every lift against the model or an exact integer contradiction on a rational stencil. [Extended checker](verify_extended.py) · [Extended certificates](extended.zip)
