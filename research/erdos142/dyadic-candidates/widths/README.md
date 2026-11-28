# The exact maximum area of the signed six-width model

For CubeJerry’s original signed six-width model with contiguous upper support and the specified local and midpoint constraints, the exact maximum over all measurable widths and all cutoffs is (17−6√2)/28 = 0.30409709377719…. The unique maximizing cutoff is (6+2√2)/21. CubeJerry supplied the lower construction. The continuous upper certificate closes the earlier finite-grid gap. This is the area of a particular construction for three-term progressions. [Proof of the exact optimum](six-width-global-optimum.md) · [CubeJerry’s construction](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md) · [Earlier finite-width estimate by @eilamc14](https://github.com/eilamc14/open-math-agents/blob/1ed27b522b8a828ba264f68a6eaf454c8ac70501/research/erdos142/TorusWidthCeilings.md)

At a common phase u, the lower heights (i+u)/n and upper offsets (j+u)/n give exact midpoint identities for even i+j. The number of available upper offsets depends on u and the actual continuous cutoff. Integrating in u covers an arbitrary cutoff, including non-grid endpoints. The numerical LP only proposes dual multipliers. Each claimed upper bound below is evaluated with integer arithmetic. [Continuous-to-finite proof and independent audit](SixWidthAudit.md)

Unpack the included certificate and replay it with a standard Python 3 installation from this directory.

```sh
python3 -m zipfile -e certificates.zip cert
python3 verify_cutoff_band.py cert
python3 verify_six_width_global.py
```

All 129 coarse cutoffs are covered. Sparse finer cutoffs use direct duals or inherit valid bounds by splitting into even and odd indices. The solver scripts record how we obtained the duals.

The optimal explicit polygon for the stated parametrized construction also has a full-measure sumset. For its canonical erosion, filling all available holes loses area at first order. Two geometry implementations agree exactly. [Sumset and hole estimates](signed-sumset-coverage.md) · [Second computation from three convex pentagons](SumsetErosionAudit.md)

The optimal cutoff is unique, and the widths admit a family of maximizers. Their lower upper-band strip is common up to translation. The estimate on the mean logarithm of the shell determinant in that strip gives an upper budget attained by the previously posted plateau construction. [Classification and stability of the maximizers](six-width-optimal-face.md) · [Shell determinant estimate and its assumptions](optimal-face-angular-budget.md)

The full optimal family also resists enlarging the angular domain while retaining all but a vanishing area of the old block, under the indicated height and fiberwise convex-potential hypotheses. [Uniform inclusion result and exact polygon replay](three-block-inclusion-rigidity.md).
