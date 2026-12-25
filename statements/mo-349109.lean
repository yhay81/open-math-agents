import Mathlib

/-!
# Polarized vs Unpolarized Jacobians: Torelli Implication and Non-Isometric Forms

Source: https://mathoverflow.net/questions/349109 (question body on non-isomorphic
curves of genus `g ≥ 2` with isomorphic unpolarized Jacobians).

1. Torelli consequence: for any map `J : C → A` from isomorphism classes of
   curves `C` to isomorphism classes of unpolarized abelian varieties `A`, and
   a polarization assignment `pol : C → P` such that `pol c₁ = pol c₂ → c₁ = c₂`
   (Torelli theorem), any two non-isomorphic curves `c₁ ≠ c₂` with `J c₁ = J c₂`
   must carry distinct polarizations (`pol c₁ ≠ pol c₂`).
2. Concrete lattice polarization non-isometry: on `ℤ²`, the two diagonal
   positive-definite symmetric matrices `Q₁ = diag(2, 2)` and `Q₂ = diag(1, 4)`
   have the exact same determinant `4`, yet are **not** `GL₂(ℤ)`-congruent
   (`¬ ∃ U ∈ GL₂(ℤ), Uᵀ Q₁ U = Q₂`), because `Q₁` takes only even values on `ℤ²`
   while `Q₂(1, 0) = 1` is odd!

What is not formalized: constructing explicit pairs of non-isomorphic curves
of genus `g ≥ 5` with isomorphic unpolarized Jacobians.

Credit: @yhay81
-/

namespace OMA.S_mo_349109

theorem main : (∀ (C A P : Type) (J : C → A) (pol : C → P), Function.Injective pol → ∀ c₁ c₂ : C, c₁ ≠ c₂ → J c₁ = J c₂ → J c₁ = J c₂ ∧ pol c₁ ≠ pol c₂) ∧ (let Q₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 2]]; let Q₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 4]]; Q₁.det = Q₂.det ∧ (∀ v : Fin 2 → ℤ, 0 < dotProduct v (Q₁.mulVec v) ↔ v ≠ 0) ∧ (∀ v : Fin 2 → ℤ, 0 < dotProduct v (Q₂.mulVec v) ↔ v ≠ 0) ∧ ¬ ∃ U : Matrix.GeneralLinearGroup (Fin 2) ℤ, U.val.transpose * Q₁ * U.val = Q₂) := by sorry

end OMA.S_mo_349109
