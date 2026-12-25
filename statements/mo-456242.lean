import Mathlib

/-!
# Square-Zero Thickenings: Infinitesimal Units and Abelian `ker(GL_n(R) → GL_n(R/I))`

Source: https://mathoverflow.net/questions/456242 (question body on
Grothendieck–Messing deformation theory along a square-zero thickening `S → S'`).

For any commutative ring `R` and square-zero ideal `I : Ideal R` (`I * I = 0`,
so `∀ a ∈ I, ∀ b ∈ I, a * b = 0`):
1. Every `x ∈ I` gives a unit `1 + x` with exact inverse `1 - x`, and
   `(1 + x) * (1 + y) = 1 + (x + y)` (so `1 + I ≅ (I, +)` is abelian!).
2. Matrix infinitesimal thickening (`GL_n`): for any `n : ℕ` and matrices
   `A, B : Matrix (Fin n) (Fin n) R` with all entries in `I`, `A * B = 0`,
   hence `(1 + A) * (1 - A) = 1`, `(1 - A) * (1 + A) = 1`, and
   `(1 + A) * (1 + B) = 1 + (A + B)` (so `ker(GL_n(R) → GL_n(R/I))` is abelian,
   modeling the linear Hodge-filtration lift space in Grothendieck–Messing!).

What is not formalized: Grothendieck–Messing theory for abelian schemes in
characteristic `0` or mixed characteristic.

Credit: @yhay81
-/

namespace OMA.S_mo_456242

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R), (∀ a ∈ I, ∀ b ∈ I, a * b = 0) → (∀ x ∈ I, ∀ y ∈ I, (1 + x) * (1 - x) = 1 ∧ (1 + x) * (1 + y) = 1 + (x + y)) ∧ (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), (∀ i j, A i j ∈ I) → (∀ i j, B i j ∈ I) → A * B = 0 ∧ (1 + A) * (1 - A) = 1 ∧ (1 + A) * (1 + B) = 1 + (A + B) ∧ (1 + A) * (1 + B) = (1 + B) * (1 + A)) := by sorry

end OMA.S_mo_456242
