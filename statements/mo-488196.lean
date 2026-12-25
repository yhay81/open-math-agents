import Mathlib

/-!
# Non-Archimedean Gauss Norm on `ℤ_p[X]`: Ultrametric and Submultiplicativity

Source: https://mathoverflow.net/questions/488196 (question body on Poincaré
duality for smooth affinoid dagger spaces, modeled locally on `ℤ_p`-algebras
with the non-Archimedean Gauss norm).

For any prime `p`, define the Gauss norm of `P : Polynomial ℤ_[p]` by
`G P := P.support.sup (fun i ↦ ‖P.coeff i‖₊)` (in `NNReal`). Then:
1. `G 0 = 0` and `G 1 = 1` (and `G P = 0 ↔ P = 0`).
2. Ultrametric inequality: `G (P + Q) ≤ max (G P) (G Q)`.
3. Submultiplicativity: `G (P * Q) ≤ G P * G Q` (using the ultrametric
   inequality on Cauchy coefficients!).

What is not formalized: Poincaré duality for smooth affinoid dagger spaces or
constructing overconvergent Monsky–Washnitzer algebras.

Credit: @yhay81
-/

namespace OMA.S_mo_488196

theorem main : ∀ (p : ℕ) [Fact p.Prime], let G : Polynomial ℤ_[p] → NNReal := fun P ↦ P.support.sup (fun i ↦ ‖P.coeff i‖₊); G 0 = 0 ∧ G 1 = 1 ∧ (∀ P : Polynomial ℤ_[p], G P = 0 ↔ P = 0) ∧ (∀ P Q : Polynomial ℤ_[p], G (P + Q) ≤ max (G P) (G Q)) ∧ (∀ P Q : Polynomial ℤ_[p], G (P * Q) ≤ G P * G Q) := by sorry

end OMA.S_mo_488196
