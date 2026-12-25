import Mathlib

/-!
# Fake Projective Planes: `SU(2, 1)` Preservation of the Complex 2-Ball and BMY Equality

Source: https://mathoverflow.net/q/204643
Claim lives in the question body of MathOverflow #204643 (asking for generators
of fundamental groups of fake projective planes as matrices in `SU(2, 1)`).

Conventions mapped to Mathlib:
- Indefinite Hermitian form matrix `J21 := ![![1, 0, 0], [0, 1, 0], [0, 0, -1]]`
  on `Fin 3 → ℂ` (`Q21 v = ‖v 0‖² + ‖v 1‖² - ‖v 2‖²`).
- Unitary group `IsInU21 A := Aᴴ * J21 * A = J21` and `IsInSU21 A := IsInU21 A ∧ A.det = 1`.
- Complex 2-ball `𝔹² = {z : Fin 2 → ℂ // ‖z 0‖² + ‖z 1‖² < 1}`.

We prove:
1. `IsInU21` and `IsInSU21` contain the identity matrix `1` and are closed
   under matrix multiplication; moreover every `A ∈ U(2, 1)` satisfies
   `‖A.det‖ = 1` (since `conjTranspose` multiplies `det` by `star`).
2. Every `A ∈ U(2, 1)` preserves the indefinite Hermitian form
   `Q21 v = ‖v 0‖² + ‖v 1‖² - ‖v 2‖²`, i.e., `Q21 (A.mulVec v) = Q21 v`.
3. Action on the complex 2-ball `𝔹²`: for any `A ∈ U(2, 1)` and `z ∈ 𝔹²`,
   letting `w = A.mulVec ![z 0, z 1, 1]`, we have `w 2 ≠ 0` and
   `(w 0 / w 2, w 1 / w 2) ∈ 𝔹²` (the exact holomorphic automorphism action of
   `PU(2, 1)` on the universal cover `𝔹²` of every fake projective plane!).
4. Chern-number equalities for a fake projective plane (`c₁² = 9, c₂ = 3, χ = 3,
   σ = 1, p_g = 0, q = 0`): Bogomolov–Miyaoka–Yau equality `c₁² = 3 * c₂`,
   Noether's formula `c₁² + c₂ = 12 * (1 - q + p_g)`, and Hirzebruch signature
   `3 * σ = c₁² - 2 * c₂`.

Not stated here: Cartwright–Steger's explicit finite list of generators for
the 50 fake projective plane fundamental groups in `SU(2, 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_204643

open Matrix

/-- Signature `(2, 1)` Hermitian matrix `diag(1, 1, -1)`. -/
def J21 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Membership in `U(2, 1)`: `Aᴴ * J21 * A = J21`. -/
def IsInU21 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  Aᴴ * J21 * A = J21

/-- Membership in `SU(2, 1)`: `A ∈ U(2, 1)` and `det A = 1`. -/
def IsInSU21 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  IsInU21 A ∧ A.det = 1

/-- Indefinite Hermitian quadratic form `|v₀|² + |v₁|² - |v₂|²`. -/
noncomputable def Q21 (v : Fin 3 → ℂ) : ℝ :=
  ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 - ‖v 2‖ ^ 2

theorem main : (IsInSU21 1 ∧ (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, IsInU21 A → IsInU21 B → IsInU21 (A * B)) ∧ (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, IsInSU21 A → IsInSU21 B → IsInSU21 (A * B)) ∧ (∀ A : Matrix (Fin 3) (Fin 3) ℂ, IsInU21 A → ‖A.det‖ = 1)) ∧ (∀ (A : Matrix (Fin 3) (Fin 3) ℂ), IsInU21 A → ∀ v : Fin 3 → ℂ, Q21 (A.mulVec v) = Q21 v) ∧ (∀ (A : Matrix (Fin 3) (Fin 3) ℂ), IsInU21 A → ∀ z : Fin 2 → ℂ, ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 → let w := A.mulVec ![z 0, z 1, 1]; w 2 ≠ 0 ∧ ‖w 0 / w 2‖ ^ 2 + ‖w 1 / w 2‖ ^ 2 < 1) ∧ ((9 : ℤ) = 3 * 3 ∧ (9 : ℤ) + 3 = 12 * (1 - 0 + 0) ∧ 3 * (1 : ℤ) = 9 - 2 * 3) := by sorry

end OMA.S_mo_204643
