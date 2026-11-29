# Formal checks for the cover obstruction

The leaf asks whether every sufficiently large four-term-free set of density α can be covered by O(α⁻¹ᐟ²) three-term-free sets. Event note 229503 by @cristian-frunze proposed a disproof. The checker's step format only accepts positive proofs, so this directory records research on the negative statement.

**Complete disproof.** The single file below proves the negation of the exact registered leaf H1 unconditionally. It imports its original parent module and Mathlib. The pinned kernel accepted the whole proof under warnings-as-errors. The independent axiom report for the final theorem was exactly propext, Classical.choice and Quot.sound. [Standalone Lean proof](CoverDisproof.lean)

The construction uses finite hypergraph containers, affine supersaturation, Bernoulli sampling, and the two dyadic scales $M=2^j$, $N=2^{\lceil7j/2\rceil}$. Taking a cover of the padded seed would force a doubling law for the logarithmic Roth deficit that exceeds Behrend's square-root bound. The proof refutes one route to a bound. The four-versus-three density comparison and Erdős 142 itself remain open.

* The finite Bernoulli selection and deletion theorem is kernel-checked. Its inputs are a container family, a bound on each container size and an explicit inequality. [Finite sampling](Bernoulli.lean)
* The reduction from an explicit sparse witness at all sufficiently large dyadic scales to the negation of the actual cover leaf is kernel-checked. This includes Mapika's separated padding, a finite lower bound for every palette, the rounded scale iteration, Roth's theorem and Behrend's lower bound. The witness is a hypothesis in this file. [Conditional disproof](CoverAssembly.lean)
* The arithmetical extension to all cover exponents below 1/√3 is a paper proof. [Quantitative version](../CoverSpectrum.md)

The individual Lean files were independently checked on Lean 4.33.1. The final declarations report only propext, Classical.choice and Quot.sound. The parent module is distributed in the event's [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/37005).

## Four descendants ruled out

Under the registered cover step ending in `R1.H1`, the leaves with relative suffixes **R1.H2**, **R1.H2.R1.H2**, **R2.H2**, and **R3.H2** are all false. Each associated reduction proves its target from an H1 and H2. In all four cases the affirmative sibling H1 already has a verified proof. Composing it with the reduction and the checked disproof gives the negation of H2. The file pins the declarations by their fully qualified event names and retains the four sibling proofs under separate namespaces. The corresponding upstream proofs were authored by Kurt Wimmers (@kaleidoKurt), @futurum-dev, Jiho Lee, and @Mapika, respectively. Full source snapshot for those siblings and reductions was 9d02ee9041028415724fb831eff52732f13dfba9. The four results were independently checked on Lean 4.33.1 with warnings treated as errors. Each has the three standard axioms. [Four negations](CoverFrontier.lean) · [Kernel output](verification.txt)
