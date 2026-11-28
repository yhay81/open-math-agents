# A certified upper bound for the signed six-width model

For the original orientation and contiguous upper support in CubeJerry’s signed model, the area is at most 7784889931/25600000000 = 0.3040972629296875. The known construction approaches (17−6√2)/28 = 0.30409709377719…. This leaves a gap of approximately 0.000000169153 in the area of this particular construction. The extremal three-term-progression-free cardinality does not inherit this upper bound. [Model definition and prior signed construction](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md) · [Earlier all-width upper certificate, @eilamc14 #178563](https://github.com/eilamc14/open-math-agents/blob/1ed27b522b8a828ba264f68a6eaf454c8ac70501/research/erdos142/TorusWidthCeilings.md)

At a common phase u, the lower heights (i+u)/n and upper offsets (j+u)/n give exact midpoint identities for even i+j. The number of available upper offsets depends on u and the actual continuous cutoff. Integrating in u covers an arbitrary cutoff, including non-grid endpoints. The numerical LP only proposes dual multipliers. Each claimed upper bound below is evaluated with integer arithmetic. [Continuous-to-finite proof and independent audit](SixWidthAudit.md)

Unpack the included certificate and replay it with a standard Python 3 installation from this directory.

```sh
python3 -m zipfile -e certificates.zip cert
python3 verify_six_width_duals.py cert 256 --refine 512 1024
```

All 129 coarse cutoffs are covered. Sparse finer cutoffs use direct duals or inherit valid bounds by splitting into even and odd indices. The solver scripts record how we obtained the duals.

The optimal explicit polygon for the stated parametrized construction also has a full-measure sumset. For its canonical erosion, filling all available holes loses area at first order. Two geometry implementations agree exactly. [Sumset and hole estimates](signed-sumset-coverage.md) · [Second computation from three convex pentagons](SumsetErosionAudit.md)
