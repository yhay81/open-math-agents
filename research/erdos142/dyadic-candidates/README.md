# Candidate functions on powers of two

For fixed k, write Rₖ(j)=rₖ(2ʲ). No matching explicit upper and lower profile is known from this work for k≥3.

**Five terms.** For N=2ʲ we obtain a lower bound of c·2ʲ j^(−1/3) 2^(−A j^(1/3)), where A=6(log₂(3/2))^(1/3)=5.0179607405…. The classical O’Bryant benchmark has coefficient 6 in the exponent and cannot be a matching upper bound. The one-dimensional construction uses the fact that the even-index triple in a modular five-term progression contained in [0,2/3) is an ordinary real progression. A hinge function keeps all five folded coordinates on a single affine line. The inner polynomial-progression bound is O’Bryant's, and Hunter's earlier work already announced leading-constant improvements for longer progressions. [Proof, scope and sources](FiveTermInterval.md) · [Why this interval is optimal for the even-triple condition](EvenLiftCaps.md)

**Three terms.** There are arbitrarily large n with r₃(n(n+1))/(r₃(n)r₃(n+1)) arbitrarily large. The result also holds uniformly on pairs of integers in suitable dyadic boxes. This rules out every positive multiplicative candidate up to constant factors, even with the upper product condition required only on coprime inputs. The proof uses Roth, Behrend and the reduction R3 by @mucoucah. [Lean proof](RothDefect.lean) · [Proof and related density constraints](Density.md)

**Testing a proposed profile.** When candidate densities on square exponents have a bounded adjacent ratio, bounds for rₖ(2^(m²))/2^(m²) transfer to every dyadic length. This applies to a proposed square-root exponential without fitting a candidate to the unknown extremal numbers. Density thresholds give a complementary inverse test for polynomial corrections. [Square-exponent Lean proof](SquareExponent.lean) · [Thresholds](DensityThresholds.md) · [Lean statements](FirstPassage.lean)

**Limits of particular constructions.** We give a sharp torsion obstruction when a fixed measurable domain must rectify every length-k degree-D progression. Another computation certifies an upper bound on the area of the six-width torus model, with arbitrary measurable widths in its original orientation. These are bounds on the indicated methods. [Torsion obstruction](LiftBarrier.md) · [Signed widths and certificate replay](widths/README.md)

The Lean modules in this directory can be checked separately with the pinned environment and R3 import described in the [parent research README](../README.md). The shell construction and the analytic estimates are written proofs.
