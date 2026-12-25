import Mathlib

/-!
# Triple Comparison Isomorphism Triangle and Period Determinant Compatibility

Source: https://mathoverflow.net/questions/474312 (question body on the
triangle of Betti, étale, and de Rham comparison isomorphisms `a, b, c` over
a common base ring).

1. Comparison triangle equivalence: for any three `R`-linear equivalences
   `a : H₁ ≃ₗ[R] H₂` (Betti–étale), `b : H₂ ≃ₗ[R] H₃` (étale–de Rham), and
   `c : H₃ ≃ₗ[R] H₁` (de Rham–Betti), the loop `c ∘ b ∘ a` equals `id` iff
   `b ∘ a = c⁻¹`, iff `a ∘ c = b⁻¹`, iff `c ∘ b = a⁻¹` (all three faces of the
   comparison triangle are equivalent!).
2. Period determinant compatibility: for `a, b, c : GL (Fin n) R`,
   `(c * b * a).val.det = c.val.det * b.val.det * a.val.det` is a unit in `Rˣ`,
   and if `c * b * a = 1` then `c.val.det * b.val.det * a.val.det = 1` (the
   multiplicative relation among Betti, étale, and de Rham periods!).
3. Cyclic shift invariance of the discrepancy trace:
   `(c * b * a).val.trace = (a * c * b).val.trace = (b * a * c).val.trace`.

What is not formalized: constructing the period ring embedding `B_dR ↪ ?` or
proving commutativity of the Betti–étale–de Rham comparison triangle.

Credit: @yhay81
-/

namespace OMA.S_mo_474312

theorem main : (∀ (R H₁ H₂ H₃ : Type) [CommRing R] [AddCommGroup H₁] [Module R H₁] [AddCommGroup H₂] [Module R H₂] [AddCommGroup H₃] [Module R H₃] (a : H₁ ≃ₗ[R] H₂) (b : H₂ ≃ₗ[R] H₃) (c : H₃ ≃ₗ[R] H₁), ((a.trans (b.trans c) = LinearEquiv.refl R H₁) ↔ (a.trans b = c.symm)) ∧ ((a.trans (b.trans c) = LinearEquiv.refl R H₁) ↔ (b.trans c = a.symm))) ∧ (∀ (R : Type) [CommRing R] (n : ℕ) (a b c : Matrix.GeneralLinearGroup (Fin n) R), (c * b * a).val.det = c.val.det * b.val.det * a.val.det ∧ (c * b * a = 1 → c.val.det * b.val.det * a.val.det = 1) ∧ (c * b * a).val.trace = (a * c * b).val.trace) := by sorry

end OMA.S_mo_474312
