# Two boundary corrections for five-term progression-free sets

For a subset of [1,2³⁰] without a five-term arithmetic progression, the following are rigorously replayable upper bounds for its size.

| Mode | Numerical inputs | Upper bound |
|---|---|---:|
| single | r₅(115) ≤ 67 | 619,490,838 |
| finite | Same entry, and certified bounds 70, 73, 75, 76 at 120, 124, 127, 128 | 619,490,822 |
| full | Published entries through 115 and the same four finite certificates | 619,490,822 |

The elementary progression of length five gives r₅(5) ≤ 4 in all modes. The four certificates in finite mode themselves require only the single external entry at 115. For each mode the input files and proof of the original window inequality are given in the adjoining directory. [Base proof and inputs](../final-dp/README.md) [Finite certificates](../aux120-127/README.md) [128-site certificate](../upper76/README.md)

A standard Python 3 interpreter verifies each result. Keep the sibling `final-dp` directory with its `replay.py` and the derivation log for the desired mode. Full mode additionally reads its two-column `A003004.txt`. The programs use integer arithmetic throughout.

```sh
python3 replay.py single
python3 replay.py finite
python3 replay.py full
python3 small_check.py
```

The small checker enumerates every progression-free set on 12 sites and samples larger sets with a fixed seed. It checks the identities below directly on 6,586 progression-free set and parameter combinations for progression lengths 3, 4 and 5. This is an independent check of the finite window formulas. [Full-size verification](verification.txt) [Small-size verification](small_verification.txt)

## Boundary occupation

Use the notation of the base proof and fix m=115, D=7841, L=D+1, a=4524 and r=67. Let S be the number of selected sites. The doubled affine numerator of the base inequality is b₀(n) and the doubled denominator is g>0, so gS≤b₀(n). Its leading coefficient P=b₀(n)−b₀(n−1) is positive. At these parameters 4(L−U(L))≥D, as checked from the cap table. Thus the variance branch of its transition bound gives the full transition term used in b₀.

In that branch the quantity Σ_z Qₘ(z)(L−Qₘ(z)) is at least (L−U(L))LS+E, where

```text
E = Σ_z Qₘ(z)(U(L)−U(v_z)).
```

Here v_z is the number of sites of the window z,z+m,…,z+Dm inside [1,n]. If n≥2mD, then for each j=1,…,D, the m left boundary windows with v_z=j contain disjoint residue classes and partition the first jm sites. The right boundary windows likewise partition the last jm sites. Putting w_j=U(L)−U(j)≥0 gives

```text
E = Σ_j w_j (number selected in the first and last jm sites).
```

If V(y) bounds r₅(y), the summand occupation is at least max(0,S−V(n−2jm)). In the doubled inequality the additional term on the left is (r−1)E. Indeed the conditional transition deficit in the base proof gains (r−1)E/(DL), and its moment denominator term is multiplied by DL. This establishes the coefficient independently of the end occupation lower bound.

## Joint integer bound for each group of boundary windows

For a fixed step 1≤ℓ<m and a fixed intersection length 1≤v≤D, the ℓ left windows partition [1,ℓv]. Write their integer occupancies as x_i. Thus Σ_i x_i≤U(ℓv), and x_i≤U(v). The same holds on the right.

Set F(x)=(x−a)(x−a−1). Truncating x_i to a leaves the sum of residuals no larger, since F(a)=0 and F is nonnegative on integers. With

```text
W = min(ℓa, ℓU(v), U(ℓv)) = ℓq+s,    0≤s<ℓ,
M = (ℓ−s)F(q)+sF(q+1),
```

we have Σ_i F(x_i)≥M. Below a the function is decreasing, so a minimizing tuple can be filled to total W, and discrete convexity then permits balancing all entries to q or q+1. The old individual estimate was ℓF(min(a,U(v))). Summing the gain over both ends gives

```text
Δ = 2 Σ_{1≤ℓ<m} (m−ℓ) Σ_{v=1}^D [M−ℓF(min(a,U(v)))].
```

The new affine numerator is b(n)=b₀(n)−2Δ for n≥(m−1)D. The first factor of two counts the two ends. The second occurs because b₀ is the doubled numerator. The resulting inequality is

```text
g S + (r−1) Σ_j w_j max(0,S−V(n−2jm)) ≤ b(n).
```

To compute U(ℓv) beyond the cap-log length of 10,000, extend the table in ascending order. Ordinary subadditivity gives U(x)≤U(x−k)+U(k) as a valid choice of cap for each of the anchor lengths k∈{115,120,124,127,128,461,1845,7381}. The shifted deletion inequality from the base proof additionally gives 4U((x−1)/4) when x≡1 mod 4, and qU(k)+floor(t U(q+1)/(q+1)) for x=qk+t and 0≤t<k. Each entry uses the current mode’s previously certified values. Taking the least of these valid choices introduces no further numerical premise.

## Integer improvement valid uniformly in the interval length

Start with V₀(x)=floor(b(x)/g) for x≥(m−1)D. Suppose V₀(x)−cᵢ has been proved for all x≥(m−1)D+i·2mD. Any integer c≥0 satisfying

```text
(r−1) Σ_j w_j max(0, floor(2jmP/g)−c+1+cᵢ) ≥ gc
```

gives the cap V₀(x)−c throughout x≥(m−1)D+(i+1)·2mD. Otherwise S≥V₀(x)−c+1. Since b(x)−b(x−2jm)=2jmP, subtracting the inside cap yields at least the displayed argument of the maximum. The left side of the preceding bound for gS would then be at least g(V₀(x)+1)>b(x).

The replay starts with c₀=0. It checks the domain for every inside call. For the final x=2³⁰ it uses the individual floors at x−2jm with the latest verified deduction, and checks that increasing the reported upper by one violates the exact integer inequality. No optimality over window sizes is required.
