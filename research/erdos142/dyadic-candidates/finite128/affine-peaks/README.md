# A finite inequality for every n starting at 2³⁰

Write r₅(n) for the largest size of a subset of [1,n] with no five distinct terms in arithmetic progression. For every integer n ≥ 2³⁰,

```text
r₅(n) ≤ floor((1,485,433,531,800 n + 56,588,787,711,152,080) / 2,575,030,147,704).
```

At n = 2⁴⁰, retaining the actual lengths of the individual residue classes gives 634,265,000,161. Repeating the previously verified bound on 2³⁰ consecutive sites gives 634,287,480,832. The table includes those two calculations and further powers of two. [Exact transcript](verification.txt) [Finite inputs and peak inequality](../peaks/README.md)

Run `python3 replay.py` in this directory with the same sibling directories as the finite mode of the peak replay. It uses the production bounds for 5, 115, 120, 124, 127 and 128, the stored derivation of the other required interval bounds, and the independent small-instance certificate through 104. [Code](replay.py) [Inputs through 104](../peak-prefix/README.md)

## Lengths of residue classes

Fix a step t and write n = qt + ℓ with 0 ≤ ℓ < t. There are ℓ classes of length q+1 and t−ℓ of length q. In class i let Mᵢ be the peak occupancy in a length-m window, and K their sum. Each peak is at most r = 67. The total window occupancy is mS for a set of size S. In each class every site belongs to exactly m windows when the indicator is extended by zero. Among the windows intersecting the class, the short end windows of length v have occupancy at most U(v). Fix a common collection I of lengths v in [1,m−1], and put A = 2|I|, E = 2Σ_{v∈I}U(v). Their combined deficit from Mᵢ is at least A Mᵢ−E for each class. The lengths used have q≥m. Thus

```text
mS ≤ (q+m−1−A)K + ℓr + tE
   = (n/t+m−1−A)K + ℓ(r−K/t) + tE
   ≤ (n/t+m−2−A+1/t)K + (t−1)r + tE.
```

The last inequality uses K ≤ rt and ℓ ≤ t−1. The first line also gives the individually evaluated bound, using the actual ℓ. The two earlier lower bounds for K from the peak calculation still apply. The replay takes the maximum of all three before rounding up.

## Uniform propagation

The preceding proof at fixed n provides an affine baseline (Pn+Q)/g before integer deductions. Once deduction c has been established above a lower endpoint, all the shorter lengths n−2mj entering the next use of the bound are in range if n is at least 2mD above that endpoint. A candidate counterexample to an additional deduction satisfies S > (Pn+Q)/g−c. The three lower bounds for K obtained by substituting this expression are ratios of affine functions in n. Their denominators are positive throughout the interval under consideration, as verified at its left endpoint. Each has limit tmP/g at infinity and attains its infimum at the left endpoint or at infinity. Since they have the same limit, the lower envelope used in the code is valid also after taking their maximum and rounding upwards. The end-window correction uses the arithmetic difference between the current and shorter affine bound, independent of n.

Starting five widths 2mD below 2³⁰ allows six rounds. They certify additional deductions 116864, 117141, 117142, 117142, 117142 and 117142, the last on the full stated range. At any particular n one can now use that iteration's previous uniform bound at the shorter lengths and substitute the exact integer division by t. All comparisons and ceilings use rational or integer operations. [Previous boundary and end-window terms](../peaks/README.md)
