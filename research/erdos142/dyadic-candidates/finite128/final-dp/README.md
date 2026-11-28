# Finite upper certificates for five-term progression-free sets at 2³⁰

Write r₅(N) for the maximum cardinality of a five-term-progression-free subset of [1,N]. The three separate replays give the following bounds.

| Replay | Numerical premises | r₅(2³⁰) is at most |
|---|---|---:|
| `single` | The tabulated bound r₅(115)≤67 | 619,492,393 |
| `finite` | The same entry and the local certificates at 120, 124, 127 and 128 | 619,491,987 |
| `full` | The bundled published entries at 1 through 115 and those four local certificates | 619,491,931 |

The elementary bound r₅(5)≤4 follows directly from the definition. An intermediate entry of 72 at length 122 is implied by the verified bound at 120 plus two sites. The finite certificates at 120, 124 and 127 form a chain from the single external table entry. The 128-site certificate also uses only that single external entry. The full table is needed only for the final row. [120-, 124- and 127-site proofs](../aux120-127/README.md) [128-site proof](../upper76/README.md) [Published OEIS numerical table](https://oeis.org/A003004/b003004.txt)

## Files and commands

A standard Python 3 interpreter suffices. Each mode checks every integer cap deduction from its permitted premises, derives the final rational inequality and checks the stated numerator and denominator.

```sh
python3 replay.py single --small
python3 replay.py finite
python3 replay.py full
```

The mandatory files for a mode are `replay.py` and its corresponding `single.proof`, `finite.proof` or `full.proof`. Full mode also reads `A003004.txt`. The `--small` flag checks the deletion inequality against exact maxima through 15 sites for lengths three, four and five. [Expected output](verification.txt)

The optional `generate.cpp` regenerates cap deductions. It takes a maximum length, an output proof path and an output table path. Its standard input is a two-column list of initial length and cap pairs. The proof replay is independent of the optimization code. The SHA-256 manifest covers the note, code, input table, proof logs and recorded output. [Checksums](SHA256SUMS)

## Shifted deletions

For q,m ≥ 1 and t ≥ 0 put N=qm+t. For each j=0,…,q, remove the interval of t sites beginning at jm+1. Its complement consists of q disjoint length-m blocks. A progression-free set A therefore has at least |A|−q r₅(m) members in each deleted interval. Summing over j counts incidences, so overlaps cause no difficulty. At each offset y=1,…,t the q+1 sites y+jm form a progression, with at most r₅(q+1) selected. Consequently

```text
r₅(qm+t) ≤ q r₅(m) + floor(t r₅(q+1)/(q+1)).
```

The proof logs apply this inequality and ordinary subadditivity and monotonicity. Each starts with the trivial cap U(v)=v. Every line has to make a strict numerical improvement using entries already verified. The resulting nondecreasing table is checked through length 10,000. The optional generator can also use a consecutive-full-block argument. None of the three bundled logs needs that additional deduction.

## The boundary-window inequality

Let A⊂[1,N] be five-term-free, S=|A| and b its indicator extended by zero to all integers. Fix m=115 with r=67. Take integers D≥m, N≥(m−1)D, a≥0. Write Hₓ(t)=Σᵢ b(x+it), with 0≤i<m, and Qₗ(z)=Σᵤ b(z+ℓu), with 0≤u≤D.

Choose u,v independently and uniformly in [0,D], and t=u−v. Expanding the square and shifting the summation variable gives

```text
E Σₓ Hₓ(t)² = mS + 2/(D+1)² Σ_{1≤ℓ<m} (m−ℓ) Σ_z Qₗ(z)².
```

For nonzero t, every occupancy Hₓ is at most r. Successive occupancies differ by b(x+mt)−b(x). Whenever their difference is ±1, the sum of H(r−H) over the two occupancies is at least r−1. Thus Σₓ Hₓ(r−Hₓ) is at least one half of (r−1)Σₓ|b(x+mt)−b(x)|. On each progression of step |mt|, runs of occupied sites have length at most four. Summed over these progressions, there are at least 2S/4 changes. A second estimate averages the number of changes over u,v. If qₓ=Qₘ(x)/(D+1), translation gives 2Σₓ qₓ(1−qₓ), at least 2S(1−U(D+1)/(D+1)). The u=v terms contribute zero. Conditional on t≠0 these two estimates give an average deficit of at least (r−1)hS, where h=max(1/4,(D+1−U(D+1))/D).

The t=0 part has Σₓ Hₓ²=m²S. Substitution in the expansion above gives

```text
Σ_{1≤ℓ<m} (m−ℓ) Σ_z Qₗ(z)² ≤ D(D+1) J S/2,
J = m(r−1+(m−1)/D) − (r−1)h.
```

For a window intersecting [1,N] in exactly v sites, its occupancy is at most U(v). At a fixed ℓ<m there are 2ℓ such windows for each v=1,…,D, and N−ℓD windows with all D+1 sites present in the ambient interval. This follows by advancing either endpoint of the window along the integers. For any integer 0≤x≤R, the quadratic inequality

```text
x² ≥ (2a+1)x − a(a+1) + P(R),
P(R) = max(0,a−R) max(0,a+1−R)
```

follows from (x−a)(x−a−1)≥0 and its monotone increase as an integer x falls below a. Sum these lower bounds and use Σ_z Qₗ=(D+1)S. For A₀=m(m−1)/2 and B₀=m(m−1)(m+1)/6, the resulting upper bound for S is

```text
[a(a+1)(A₀N+B₀D) − 2B₀ Σ_{v=1}^D P(U(v)) − (A₀N−B₀D)P(U(D+1))]
/ [(2a+1)(D+1)A₀ − D(D+1)J/2].
```

The replay checks positivity of the denominator. At N=2³⁰ the single mode uses D=7380, a=4258. The finite and full modes use D=7841, a=4524. The final floor is computed from the exact fraction.
