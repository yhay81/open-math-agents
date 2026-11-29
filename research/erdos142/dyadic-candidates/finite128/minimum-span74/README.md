# Testing the smallest span of a 74-point five-term-free set

Every row below records a completed exclusion of a 74-point subset with no five distinct sites in arithmetic progression. Thus r₅(n)≤73 at each listed length. The starting cap r₅(124)≤73 and the stronger r₅(123)≤72 have independent interval certificates. A first interval of length n admitting 74 sites must contain both endpoints, since deleting an empty endpoint would reduce its span. At n=125, the first two and last two sites must all be present, since removing either two leaves 123 sites. [Earlier finite caps](../aux120-127/README.md) [123-site refinement](../refined-intervals/README.md) [Prefix through 115](../finite115/README.md)

| Span | Endpoint width | Solver | Pieces | Primary masks | Independent enumeration |
|---:|---:|---|---:|---:|---|
| 125 | 2 | baseline | 3,073 | 970,638,680 | [Audit](coverage125.txt) |

Every candidate embeds in [1,128] flush with either end. We apply three additional certified facts for such a 74-point set: each parity has at most 40 sites, each contiguous half of length 64 at most 39 sites, and each class modulo five at least six sites. The two embeddings yield caps on the first and last 64 sites of [1,n], even when these intervals overlap. Translating a candidate only permutes residue classes. The included standalone packets prove each input by exhaustive computation. [Parity occupancy](inputs/parity/README.md) [Half-interval occupancy](inputs/halves/README.md) [Residue occupancy](inputs/residues/README.md)

The solver enumerates physical endpoint patterns, propagates caps on arithmetic windows, and chooses the denser parity. In a 37–37 split it assigns ownership to one physical parity for each endpoint pattern before any reflection. If both choices have equal estimated cost it uses the even-indexed sites in zero-based coordinates. A group that contains a tie-owning pattern retains the tied cardinality, with the owner checked individually on its member cases. The complementary search uses forbidden edges and exact branch-and-bound. Its half caps bound the number of available points outside a half plus 39 minus the number already fixed inside the half on the primary parity. Its residue ranks require enough sites in every class. [Description of the complementary search](../refined-intervals/README.md)

The independent inventory uses Python integer binomial coefficients to reconstruct every tie owner. It reconstructs all endpoint cases and invokes a separate C++ program enumerating the quarter sites in reverse order. It matches each source-cardinality range against the production transcript. The positive control contains 64 actual 5-free sites satisfying all three additional necessary restrictions; both parity choices recover all sites. The control validates the success branch and is separate from the exclusion of 74 points.

## Replay

Use Python 3 and a C++20 compiler supporting 128-bit unsigned integers. From this directory run

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
c++ -O3 -std=c++20 quarters.cpp -o quarters
c++ -O3 -std=c++20 positive.cpp -o positive
./positive 128 64 < control.txt
```

Process the table in increasing span order. For each row set n to the span, w to its endpoint width, and exe to `./verify` for the baseline rows. Then run

```sh
WIDTH="$w" "$exe" "$n" 74 --pieces-from 0 > new-run.txt
python3 -B check_plan.py "$n" --solver "$exe" --width "$w" --transcript new-run.txt
python3 -B check_plan.py "$n" --solver "$exe" --width "$w" --transcript "run$n.txt"
```
