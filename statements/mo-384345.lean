import Mathlib

/-!
# Hierarchy of Adequate Equivalence Relations and Beilinson's Conjecture

Source: https://mathoverflow.net/questions/384345 (question body on the
variant of Standard Conjecture D / Beilinson's conjecture stating that
rational and homological equivalence coincide on cycles tensored with `ℚ`).

Given a `ℚ`-vector space `Z` of algebraic cycles with nested equivalence
subspaces `rat ≤ alg ≤ hom ≤ num : Submodule ℚ Z`:
1. Quotient surjections form a chain `Z/rat ↠ Z/alg ↠ Z/hom ↠ Z/num`.
2. Beilinson collapse: if `rat = hom` (rational = homological) and `hom = num`
   (Standard Conjecture D), then ALL four adequate equivalence relations
   coincide (`rat = alg ∧ alg = hom ∧ hom = num`), inducing canonical linear
   equivalences between all four cycle groups.
3. Dimension squeeze (finite-dimensional case):
   `finrank (Z/num) ≤ finrank (Z/hom) ≤ finrank (Z/alg) ≤ finrank (Z/rat)`,
   and `rat = hom ↔ finrank (Z/rat) = finrank (Z/hom)`.
4. Base-change persistence: if a linear map `f : Z₁ →ₗ[ℚ] Z₂` maps `rat₁` into
   `rat₂` and `hom₁` into `hom₂`, and `rat₁ = hom₁`, then `f` descends to a
   well-defined map `Z₁/hom₁ →ₗ[ℚ] Z₂/rat₂`.

What is not formalized: Chow groups of products of curves over finite fields
or proving Beilinson's conjecture / Standard Conjecture D.

Credit: @yhay81
-/

namespace OMA.S_mo_384345

theorem main : ∀ (Z : Type) [AddCommGroup Z] [Module ℚ Z] (rat alg hom num : Submodule ℚ Z), rat ≤ alg → alg ≤ hom → hom ≤ num → (rat = hom → hom = num → rat = alg ∧ alg = hom ∧ hom = num ∧ Nonempty ((Z ⧸ rat) ≃ₗ[ℚ] (Z ⧸ num))) ∧ (FiniteDimensional ℚ Z → Module.finrank ℚ (Z ⧸ num) ≤ Module.finrank ℚ (Z ⧸ hom) ∧ Module.finrank ℚ (Z ⧸ hom) ≤ Module.finrank ℚ (Z ⧸ alg) ∧ Module.finrank ℚ (Z ⧸ alg) ≤ Module.finrank ℚ (Z ⧸ rat) ∧ (rat = hom ↔ Module.finrank ℚ (Z ⧸ rat) = Module.finrank ℚ (Z ⧸ hom))) ∧ (∀ (Z₂ : Type) [AddCommGroup Z₂] [Module ℚ Z₂] (rat₂ hom₂ : Submodule ℚ Z₂) (f : Z →ₗ[ℚ] Z₂), rat = hom → (∀ x ∈ hom, f x ∈ hom₂) → hom₂ ≤ rat₂ → ∃ g : (Z ⧸ hom) →ₗ[ℚ] (Z₂ ⧸ rat₂), ∀ x : Z, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x)) := by sorry

end OMA.S_mo_384345
