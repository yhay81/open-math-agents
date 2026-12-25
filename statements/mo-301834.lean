import Mathlib

/-!
# Hecke-algebra field decomposition and dimension formula for J₁(p) ~ ⊕_f A_f

Source: https://mathoverflow.net/q/301834 (question body).

The question recalls Shimura's decomposition: for an odd prime `p`, the
Jacobian `J₁(p)` of `X₁(p)` is isogenous to a direct sum `⊕_f A_f` indexed by
Galois orbits of weight-2 Hecke eigen cusp forms, where each simple factor
`A_f` has dimension `[K_f : ℚ]` (the degree of its Hecke eigenvalue field).

Conventions mapped to Mathlib:
- `ι : Type u` with `[Fintype ι]` indexes the Galois orbits `[f]`, and
  `K : ι → Type v` assigns to each orbit a finite-dimensional field extension
  of `ℚ` (`[Field (K i)]`, `[Algebra ℚ (K i)]`, `[Module.Finite ℚ (K i)]`).
- `T : Type w` with `[CommRing T]`, `[Algebra ℚ T]` models the semisimple
  anemic Hecke algebra equipped with a `ℚ`-algebra isomorphism
  `e : T ≃ₐ[ℚ] (∀ i : ι, K i)`.
- We prove: (1) `Module.finrank ℚ T = ∑ i : ι, Module.finrank ℚ (K i)` (the
  total dimension equals the sum of factor dimensions `[K_f : ℚ]`),
  (2) every factor has positive dimension `1 ≤ Module.finrank ℚ (K i)`, so
  `Fintype.card ι ≤ Module.finrank ℚ T`, with equality iff every factor has
  dimension `1` (the elliptic-curve case `K_f ≅ ℚ`), and
  (3) `Module.finrank ℚ (K i) = 1 ↔ Function.Surjective (algebraMap ℚ (K i))`.

Not formalized: the construction of `X₁(p)`, `J₁(p)`, modular forms, or the
open classification of which factors `A_f` are themselves Jacobians of curves.

Credit: @yhay81
-/

namespace OMA.S_mo_301834

universe u v w

theorem main : ∀ {ι : Type u} [Fintype ι] {K : ι → Type v} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)] {T : Type w} [CommRing T] [Algebra ℚ T], (T ≃ₐ[ℚ] (∀ i : ι, K i)) → Module.finrank ℚ T = ∑ i : ι, Module.finrank ℚ (K i) ∧ (∀ i : ι, 1 ≤ Module.finrank ℚ (K i)) ∧ Fintype.card ι ≤ Module.finrank ℚ T ∧ (Fintype.card ι = Module.finrank ℚ T ↔ ∀ i : ι, Module.finrank ℚ (K i) = 1) ∧ (∀ i : ι, Module.finrank ℚ (K i) = 1 ↔ Function.Surjective (algebraMap ℚ (K i))) := by sorry

end OMA.S_mo_301834
