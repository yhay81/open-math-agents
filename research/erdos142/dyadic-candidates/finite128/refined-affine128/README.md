# Upper bounds for every interval length from 2³⁰

Let r₅(n) be the maximum number of sites in [1,n] avoiding every five-term arithmetic progression of positive common difference. For all integers n≥2³⁰,

```
r₅(n) ≤ floor((1,783,529,478,400 n + 66,887,375,923,525,400) / 3,113,003,181,618).
```

Using the actual residue-class lengths for each displayed n gives the individual column. All results use the certified r₅(127)≤74 and r₅(128)≤74 and the complete finite ranks through 115. [128-site and earlier interval certificates](../refined-intervals/README.md) [Finite ranks](../finite115/README.md)

| j | Affine bound on r₅(2ʲ) | Individual bound |
|---:|---:|---:|
|30|615,199,205|615,199,204|
|31|1,230,376,923|1,230,376,915|
|32|2,460,732,360|2,460,732,348|
|36|39,371,395,477|39,371,395,461|
|40|629,942,005,343|629,942,005,327|
|50|645,060,591,491,208|645,060,591,491,192|

The proof uses the already verified correction for the rise and fall of length-128 arithmetic windows. It tracks the exact quotient and remainder of n on division by each window step, propagating integer deductions on successively shorter host intervals. The previous all-length proof derives these identities for arbitrary parameters. Here the parameters are m=128, r=74, D=18,281 and a=10,474. The refined dyadic packet supplies the finite cap table and the affine supporting line for the peak penalty. The integer replay checks all uniform ranges, denominators and final rejection margins. [All-length argument](../affine-peaks/README.md) [Finite cap table and peak correction](../refined-dyadic128/README.md)

Run `python3 -B replay.py` from this directory, keeping the same sibling packets used by `refined-dyadic128`. [Integer transcript](verification.txt)
