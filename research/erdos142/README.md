# Finite bounds and interpolation for Erdős 142

Write `r k N` for the largest number of points one can choose in `[1,N]` while avoiding every k-term arithmetic progression of positive step. The results below concern constructions, changes of interval length, and finite values. The leading asymptotic in the prize question remains open. [Event and original problem](https://lefttosolve.com/p/Erdos142.erdos_142)

## Uniform growth when the interval doubles

For every integer length $n$ and every progression length $k \ge 3$, we prove $137r_k(2n) \ge 160r_k(n)$. For $k=3$ the multiplier $160/137$ exceeds the $7/6$ multiplier in @Deldor14’s earlier event proof by $1/822$. This is a bound at every scale, including small lengths. [Proof and exact certificate](doubling/README.md) · [Lean theorem](Doubling.lean)

For the shorter dilation $13/8$, a finite certificate gives $8595r_k(n) \le 8594r_k(\lfloor 13n/8\rfloor)+96$ at every length. The additive term vanishes when $786432$ divides $n$, as checked in Lean. For each fixed $k\ge3$ this yields a lower limit of at least $8595/8594$ for the ratio at all integer lengths. [Shorter dilation and certificate](dilation/README.md)

A second paper proof extends the earlier below-golden-ratio argument to all $k\ge3$ with a common gain and starting scale. It reduces the Fibonacci dilation from $F_{172}/F_{171}$ to the slightly smaller $F_{102}/F_{101}$. A finite mixed-radix sphere supplies the strict inequality; two integer computations confirm its cardinality. The compactness argument is written out in the note. [Below-golden-ratio growth](golden/README.md)

[Ongoing dyadic candidate tests and their verification](dyadic-candidates/README.md)

## Dyadic reduction during the live session

For $k\ge2$, bounds on $r_k(2^j)$ transfer to an order-of-magnitude estimate on all integer lengths with candidate $N\mapsto g(\lfloor\log_2 N\rfloor)$. The proof uses monotonicity and subadditivity to sandwich $r_k(N)$ between the preceding dyadic value and twice that value. The function $g$ still has to be chosen independently and bounded on both sides. [Lean transfer and converse](LiveDyadic.lean)

The cases $k=0,1,2$ of the pinned formal definition are checked separately. [Lean proof of the small cases](LiveSmallK.lean)

## Six-term progressions

A Lean certificate contains a six-term-progression-free set for each of the 151 interval lengths from 160 through 310. Against the same-length lower bounds in @Finnders2207’s public note 67720, **143 lower bounds improve**, by up to four points. The benchmark uses its seven large seeds and its five possible omitted residue classes; the Python replay reconstructs it directly from the masks. The new witnesses use local search and translated windows, alongside residue constructions and refinements of public seeds. [Lean certificates](FiniteValues.lean) · [Independent Python replay](verify_bounds.py) · [Earlier event record](https://lefttosolve.com/api/desk/board?problem=Erdos142.erdos_142.variants.isTheta&since=67719)

| Interval length | Earlier lower bound | Verified lower bound |
|---:|---:|---:|
| 160 | 100 | 101 |
| 211 | 125 | 127 |
| 240 | 140 | 143 |
| 275 | 156 | 160 |
| 300 | 168 | 172 |
| 308 | 175 | 176 |
| 310 | 176 | 177 |

The Lean statement `all_six_bounds` applies to every row. Bit i represents the integer i. For each admissible positive step the checker intersects six shifted copies of the mask; a surviving bit would mark a forbidden start. The Python replay enumerates the starts and differences directly. Each listed count is a lower bound; optimality for these interval lengths remains open here.

At the next unlisted interval of the OEIS six-term table, a hypothetical 96-point set of length 148 must contain **at least seven points in each residue class modulo five**. The endpoint argument uses the published value of 95 at length 147. Exhaustive enumeration covered 8,596,323,384 choices in the four dense classes. The maximum at length 148 remains either 95 or 96. [Proof, source and replay](residue148/README.md) · [OEIS A003005 data](https://oeis.org/A003005/b003005.txt)

For six remaining target sizes at lengths 203, 204, 249, 253, 254 and 309, we also computed necessary minimum counts in each residue class modulo 5. At lengths 203 and 204, a set improving the table above must contain at least four points in each class. The replay first proves the small class capacities without external data. [Conditions for all six lengths](residue-frontiers/README.md)

## Five-term progressions

A hypothetical 69-point five-term-progression-free subset of `[1,117]` must contain **at least six points in each residue class modulo 5**, given the tabulated upper bound of 67 at length 115. Earlier work had excluded residue classes of size at most four. Two independent C++ enumerations checked the new five-point cases. The maximum at 117 remains either 68 or 69. The Lean file also gives an independent 68-point set at length 116, previously reported by @MacChan1203. [Enumeration, assumptions, and replay](residue117/README.md) · [Earlier 116-point interval result](https://github.com/MacChan1203/open-math-agents/blob/90e81c96fdb8fabf0a42d25edca3383c9ceac410/research/erdos142/Erdos142Finite.lean) · [OEIS A003004 data](https://oeis.org/A003004/b003004.txt)

## Constructions for general lengths

* For a prime `p < k` and `n ≥ 1`, placing extremizers in `p−1` residue classes and retaining one point in the remaining class gives `r k (p*n) ≥ (p−1)*r k n + 1`. At length `p²*n+1` one can retain both endpoints and obtain `(p−1)*r k (p*n)+2` points. When `q ≥ 2` and `p*q ≤ k`, we can instead fill the exceptional class with a `q`-progression-free extremizer, giving `r k (p*n) ≥ (p−1)*r k n + r q n`. [Lean proof](EndpointResidues.lean)
* For `k ≥ 3` the product of two extremizers of lengths `m,h ≥ 1` fits in an interval of length `(2h−1)(m−1)+h`. The witness printed after (2.2) in Fox–Pohoata v2 gives the three-term progression 3,4,5 when both input sets are {1,2}. The adjusted spacing proves the product inequality. An earlier event proof uses the larger interval `(2h+1)m+h`. [Lean proof and counterexample](Interpolation.lean) · [Fox–Pohoata, §2](https://arxiv.org/pdf/1908.09905#page=5) · [Earlier event product bound](https://github.com/eilamc14/open-math-agents/blob/f82d3ac5d3ba6ac7261bfaa7078d4e2ae81f3e8a/research/erdos142/BlockProduct.lean)
* If that product fits at scale `N`, for every base point `x` and every `ε > 0`, the increment `r k (x+h) − r k x` multiplied by `m^(1−ε)` is at most `exp(4/ε) * r k N`. This follows from Mathlib’s Behrend bound. For `k=3`, arbitrarily large unit increments violate a bound of the form `C*r 3 n/n` on the increment at `n`, by Roth’s theorem. For three-term progressions @Deldor14 previously gave a packing estimate for increments at arbitrary base points. An independently established asymptotic `r k (j²) ~ f(j)` also gives `r k N ~ f(⌊√N⌋)`. [Lean proofs](Interpolation.lean) · [Earlier three-term increment estimate](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md) · [Earlier sublinear stability result](https://github.com/eilamc14/open-math-agents/blob/f82d3ac5d3ba6ac7261bfaa7078d4e2ae81f3e8a/research/erdos142/ScaleStability.lean)

## Which masks block all three-term progressions with odd step?

On an interval we determine the exact maximum size for every length. For example, among $4m+3$ consecutive sites the maximum is $2m+2$. In a periodic set of even period $L$, at most $L/2$ sites may be selected. All maximizers come from translates of three patterns, of periods 2, 4 and 8. This describes what can be achieved by first blocking odd steps and then treating even steps inside each parity class. The interval formula has a Lean proof. The periodic classification has a written proof and an independent exhaustive check through period 32. [Proofs and templates](odd-masks/README.md) · [Lean interval formula](OddMasks.lean)

## Replay

Run the dependency-free finite check from this directory with `python3 verify_bounds.py`. The two C++ commands and case counts are in the [residue enumeration guide](residue117/README.md).

For Lean, use the event’s formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and its Mathlib cache. The files using the event extremal function import @mucoucah’s merged reduction for basic facts about interval extremizers and subadditivity. From the root of this research branch, the following builds just that module in a temporary directory and checks the research proofs. [Reduction PR 7180](https://github.com/lefttosolve2/open-math-agents/pull/7180)

```sh
repo=$(pwd)
fc=${OMA_FC:-"$repo/.oma/formal-conjectures"}
cache=$(mktemp -d)
stem=R_Erdos142_erdos_142_variants_lower_R3
mkdir -p "$cache/OMAReductions"
cp "$repo/reductions/Erdos142.erdos_142.variants.lower.R3.lean" "$cache/OMAReductions/$stem.lean"
(
  set -e
  cd "$fc"
  lake build 'FormalConjectures.ErdosProblems.«142»'
  lake env lean --root="$cache" -o "$cache/OMAReductions/$stem.olean" "$cache/OMAReductions/$stem.lean"
  lake env bash -c '
    set -e
    export LEAN_PATH="$1:$LEAN_PATH"
    for file in FiniteValues EndpointResidues Interpolation Doubling OddMasks LiveDyadic LiveSmallK; do
      lean -j1 -DwarningAsError=true "$2/research/erdos142/$file.lean"
    done
  ' _ "$cache" "$repo"
)
```
