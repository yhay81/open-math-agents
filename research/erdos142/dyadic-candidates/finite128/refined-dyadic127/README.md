# A dyadic upper bound from the 127-site interval certificate

Every subset of [1, 2³⁰] avoiding five distinct points in arithmetic progression has at most **619,421,365 elements**. The preceding bound was 619,421,368. The new finite premise is an exhaustive exclusion of 75 sites from a five-term-free subset of [1,127]. The initial segment of finite capacities through 115 has replayable upper certificates and lower witnesses. [Refined interval certificates](../refined-intervals/README.md) [Earlier 128-site certificate](../upper75/README.md) [Prefix through 115](../finite115/README.md) [Earlier dyadic certificate](../peaks/README.md)

The replay uses the sliding-window inequality with window length 115, occupancy cap 67, upper step 18,451 and integer parameter 10,644. It applies the same inequality to five nested ranges of host lengths, then checks the next integer at 2³⁰. Its violation has positive integer margin **1,060,139,275,664**. [Integer transcript](verification.txt) [Proof of the sliding-window correction](../peaks/README.md)

## Finite inputs

The upper-cap table starts from the previously checked proof log, the finite prefix, and the certified limits 70, 72, 73, 74, 74 and 75 at lengths 120, 123, 124, 126, 127 and 128. The recurrence uses monotonicity, an extra site increasing the maximum by at most one, and interval partitions. More precisely, for every q,m≥1 and t≥0,

```
r₅(qm+t) ≤ q r₅(m) + floor(t r₅(q+1)/(q+1)).
```

For each j from 0 through q, remove the t-site interval beginning at jm+1. The complement partitions into q intervals of length m. Each removed interval therefore contains at least |A|−q r₅(m) selected sites. Upon summing these inequalities, every one of the t offsets contributes a progression of length q+1 with spacing m, which contains at most r₅(q+1) selected sites. This counting remains valid for overlapping removed intervals. The recurrence also uses r₅(4m+1)≤4r₅(m), the t=1,q=4 case because r₅(5)=4. [Base finite inequality and proof-log format](../final-dp/README.md) [Earlier interval certificates](../finite120_124/README.md)

If the cap table is below h at all lengths less than v, then every interval containing h selected sites has length at least v. The resulting lower wait times give the rise-and-fall penalty of the sliding-window proof. Finite caps for longer windows are computed by the same elementary recurrences. All arithmetic determining the public integer uses exact integers and fractions. [Full correction proof](../peaks/README.md)

## Replay

From this directory run `python3 -B replay.py`. Keep the sibling directories `boundary75`, `final-dp` and `finite115` in their original relative locations. The separate `refined-intervals` packet replays the improved finite input. The script prints the final upper bound and the margin rejecting one more site.
