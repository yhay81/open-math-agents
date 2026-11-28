# A correction from the rise and fall of finite arithmetic windows

Every subset of the integers from 1 through 2³⁰ that contains no five distinct terms in arithmetic progression has at most **619,421,368** elements. The calculation uses the earlier cap r₅(115) ≤ 67 and the finite certificates for 120, 124, 127 and 128 sites. With just the 115-site cap and a small independent search through 104, the same argument gives **619,421,385**. Neither bound requires a hypothesis on the asymptotic behavior of r₅. [115-site data](https://oeis.org/A003004) [120–127 certificates](../aux120-127/README.md) [128 certificate](../upper75/README.md) [Small search](../peak-prefix/README.md)

| Mode | Upper bound | Amount by which the next integer violates the inequality |
|---|---:|---:|
| finite | 619,421,368 | 752,364,487,880 |
| full | 619,421,368 | 1,525,398,973,538 |
| single | 619,421,385 | 446,826,108,076 |

## Replay

Keep the sibling directories `peak-prefix`, `boundary75` and `final-dp`. Run the following in this directory using standard Python 3. Finite and full modes use the proof log of the same name in `boundary75`. Single mode reads the log in `final-dp`. Full mode additionally reads the A003004 table in `final-dp`. The logs record derivations of the interval caps and are checked line by line. The common proofs for the short caps through 104 are independently replayable. [Log format and base window inequality](../final-dp/README.md) [End terms](../boundary-refined/README.md) [Stronger 128-site input](../boundary75/README.md)

```sh
python3 replay.py finite
python3 replay.py full
python3 replay.py single
python3 small_check.py
```

The production replay uses integers and rational arithmetic. Its parameters are n=2³⁰, m=115, r=67, D=18,451, L=D+1 and a=10,644. The independent small check constructs five-, four- and three-term-free sets directly, computes their window traces and verifies the displayed inequalities on 1,080 examples. [Production transcript](verification.txt) [Small checks](small_verification.txt)

## The cost of a window reaching height h

Write the indicator of the set as b, extended by zero. For a nonzero step t, work on one residue class modulo |t| and consider all windows of length m along this class. Their occupancies H change by −1, 0 or 1, stay between 0 and r, and start and end at zero. Put F(j)=j(r−j). Each edge from height x to height y has residual cost

```text
(F(x)+F(y)−(r−1)|x−y|)/2.
```

A step between j and j+1 therefore costs w(j)=j(r−j−1). A stationary step at j costs F(j). Summing the costs gives Σ F(H)−(r−1)TV(H)/2, where TV(H) is the sum of absolute changes.

If the trace reaches h, first follow it from zero to its first visit to h. Select one upward edge across each level j<h as a reserved edge. Their combined cost is Σ_{j<h} w(j). The time indices of upward steps form a five-term-free set, since the incoming site is selected at each increase and is an affine function of its time with nonzero slope. The analogous assertion holds on traversing the path backward from its terminal zero to its last visit to h, using the selected outgoing sites of downward steps.

For any positive integer e, the concavity of w means that the indices j<h with w(j)≥e form a consecutive interval [aₑ,bₑ) of length qₑ, or are empty. Take the part of the ascent ending at its first visit to bₑ and starting at the last preceding visit to aₑ. It has at least qₑ upward edges, and its edge times form a consecutive interval. Write T(q) for any certified lower bound on the length of an interval containing q selected sites. This crossing has at least T(qₑ) edges. Every crossing edge costs at least e, including stationary steps at its interior heights since F(j)≥w(j). At most qₑ of its edges are reserved. There are thus at least T(qₑ)−qₑ other edges of cost ≥e. For an empty interval put T(0)=0. Summing over e counts each unreserved edge at most its cost. The return journey uses disjoint edges with the same bound. We have proved
     
```text
B(h) = 2 [Σ_{0≤j<h} w(j) + Σ_{e≥1}(T(qₑ)−qₑ)]
Σ F(H) − (r−1)TV(H)/2 ≥ B(h).
```

For r=67 the maximum qₑ is 65. The short caps through 104 suffice, taking 105 as a valid lower length when every length through 104 has cap below q. The replay sorts the w(j) to count at once the number of thresholds giving each q. It finds B(67)=143178 and C=17574/7, where C is the largest slope [B(r)−B(h)]/(r−h) for h<r. If K is the sum of peak heights over all t residue classes for a positive t, the total residual is at least

```text
Φₜ = max(0, ceil(t B(r) − C(rt−K))).
```

## The two ends of every residue class

Let S be the full number of selected sites. A residue class contains n_c host sites, S_c selected sites and has peak M_c. Exactly n_c+m−1 translated windows intersect the host when n_c>0. For n_c≥m−1, counting their occupancies gives m S_c. The two end windows of each intersection length v=1,…,m−1 are distinct, even when n_c=m−1. Each has at most min(M_c,u(v)) sites for any valid short cap u(v). Consequently

```text
m S_c ≤ (n_c+m−1)M_c − 2 Σ_{v=1}^{m−1} (M_c−u(v))₊.
```

Put J=ceil(n/t)+m−1. Choose any fixed I⊆{1,…,m−1}, A=2|I| and E=2Σ_{v∈I}u(v). Sum over classes, using n_c+m−1≤J and (M_c−u(v))₊≥M_c−u(v) on I. Whenever J>A, this yields

```text
K ≥ max(ceil(mS/J), ceil((mS−tE)/(J−A))).
```

The implementation uses I={v : u(v)≤r−1}. It also uses the elementary extension u(v)≤64+(v−104) above the verified 104-site prefix. The short caps are intersected with the mode's valid cap table. All required denominators are positive at the certificate parameters.

## Adding the residual to the moment bound

In the boundary proof one chooses two indices from 0,…,D independently and uniformly. Their absolute difference equals t>0 with probability 2(L−t)/L². The previous transition estimate charges (r−1)TV(H)/2 against ΣF(H). The residual proved above adds to it for each t. Multiplying by L² in the normalization of the base proof gives the following integer inequality for every such set. The earlier boundary terms and affine coefficients g,P,Q are derived in the linked proof. Write U for the interval-cap table, wⱼ=U(L)−U(j), and V for any available cap at the indicated smaller length. [Boundary proof and coefficient derivation](../boundary-refined/README.md)

```text
g S + (r−1)Σ_{j=1}^D wⱼ max(0,S−V(n−2jm))
    + 2Σ_{t=1}^D (L−t) Φₜ  ≤  Pn+Q .
```

Here Φₜ is evaluated with the lower bound on K. The replay verifies 4(L−U(L))≥D, so the branch of the base estimate carrying the displayed boundary term is available. It extends the original cap table beyond 10,000 using ordinary subdivision, the shifted deletion inequality and monotonicity. The affine right side includes the previous integer correction to the end slices.

## Transfer to nearby interval lengths

Write V₀(x)=floor((Px+Q)/g). Suppose a deduction c₀ from V₀ at every required smaller length is available. To prove a deduction c at a new length x, assume S≥V₀(x)−c+1. This gives

```text
S−V(x−2jm) ≥ floor(2jmP/g)−c+1+c₀.
```

For simultaneous estimates over xmin≤x≤n, substitute S>(Px+Q)/g−c in the two bounds on K and use ceil(x/t)≤(x+t−1)/t. Before taking ceilings the resulting lower bounds are

```text
t m (Px+Q−gc) / [g (x+mt−1)]
t [m(Px+Q−gc)−gtE] / [g (x+(m−A)t−1)].
```

Each is the quotient of two affine functions with positive denominator on the interval. Its smaller endpoint value is a lower bound throughout. Positivity of the relaxed numerators is checked at both ends as well. For each t take the larger of the two resulting integer lower bounds before evaluating Φₜ. If the combined extra terms are at least gc, the assumed S would give a left side at least g(V₀(x)+1)>Px+Q. Therefore V₀(x)−c is valid throughout this interval.

The earlier deduction is first reproduced with the boundary term alone. Five successive steps apply the stronger inequality, moving the lower endpoint forward by 2mD each time. Finally the program checks the individual floors at every inside length n−2jm and the exact J for each t at n. Finite mode yields successive peak deductions 116863, 117140, 117141, 117141, 117141. Testing the next integer after 619,421,368 gives the positive rejection margin in the table.
