import Mathlib

/-!
# Convolution Algebra of a Fiber Product and Commutant Characterization (MO 11275)

Source: https://mathoverflow.net/q/11275
Claims live in Question body:
- Question recalls the Chriss–Ginzburg convolution algebra formalism: `Ext` algebras between
  pushforwards of constant sheaves are realized via convolution on fiber products `Y ×_X Y`,
  with Yoneda composition corresponding to the convolution product.

Conventions mapped to Mathlib:
- Given finite types `X Y : Type u` (`[Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]`),
  a commutative ring `R : Type v`, and a map `π : Y → X`, model functions on the fiber product
  `Z = {(y₁, y₂) ∈ Y × Y | π y₁ = π y₂}` as matrices `M : Matrix Y Y R` supported on `Z`
  (`∀ y₁ y₂, π y₁ ≠ π y₂ → M y₁ y₂ = 0`), with convolution product `(M * N) y₁ y₃ = ∑ y₂, M y₁ y₂ * N y₂ y₃`.
- We prove:
  1. `convSubalg R π` is a unital `R`-subalgebra of `Matrix Y Y R` (closed under `0, 1, +, -, •, *`).
  2. `Matrix Y Y R` is `R`-algebra isomorphic to `Module.End R (Y → R)`, identifying convolution
     with endomorphism composition (Yoneda product).
  3. **Exact commutant characterization**: a matrix `M : Matrix Y Y R` belongs to `convSubalg R π`
     if and only if it commutes with every diagonal multiplication operator `Matrix.diagonal (φ ∘ π)`
     for `φ : X → R`.
  4. **Exact rank / basis equivalence**: `convSubalg R π` is `R`-linearly equivalent to functions
     on the fiber product `{q : Y × Y // π q.1 = π q.2} → R`, whose cardinality equals
     `∑ x : X, (Fintype.card {y : Y // π y = x}) ^ 2`.

What is not stated: Borel–Moore homology of algebraic varieties, derived categories of perverse
sheaves / `𝒟`-modules, or microlocal vanishing cycles.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_11275

/-- The fiber-product convolution `R`-subalgebra of `Matrix Y Y R` associated to `π : Y → X`. -/
def convSubalg {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (R : Type v) [CommRing R] (π : Y → X) : Subalgebra R (Matrix Y Y R) where
  carrier := {M | ∀ y₁ y₂ : Y, π y₁ ≠ π y₂ → M y₁ y₂ = 0}
  mul_mem' {M N} hM hN y₁ y₃ hne := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y₂ _
    by_cases h12 : π y₁ = π y₂
    · have h23 : π y₂ ≠ π y₃ := fun h => hne (h12.trans h)
      rw [hN y₂ y₃ h23, mul_zero]
    · rw [hM y₁ y₂ h12, zero_mul]
  one_mem' y₁ y₂ hne := by
    have : y₁ ≠ y₂ := fun h => hne (congrArg π h)
    exact Matrix.one_apply_ne this
  add_mem' {M N} hM hN y₁ y₂ hne := by
    change M y₁ y₂ + N y₁ y₂ = 0
    rw [hM y₁ y₂ hne, hN y₁ y₂ hne, add_zero]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' r y₁ y₂ hne := by
    have : y₁ ≠ y₂ := fun h => hne (congrArg π h)
    change Matrix.scalar Y r y₁ y₂ = 0
    simp [Matrix.scalar_apply, this]

/-- Convolution equals endomorphism composition via `Matrix Y Y R ≃ₐ[R] End_R(Y → R)`,
`convSubalg R π` is the exact commutant of fiberwise diagonal operators `φ ∘ π`, and it is
`R`-linearly equivalent to functions on the fiber product `Y ×_X Y` of cardinality
`∑ x, |π⁻¹(x)|²`. -/
theorem main : ∀ (X Y : Type u) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (R : Type v) [CommRing R] (π : Y → X), Nonempty (Matrix Y Y R ≃ₐ[R] Module.End R (Y → R)) ∧ (∀ M : Matrix Y Y R, M ∈ convSubalg R π ↔ ∀ φ : X → R, M * Matrix.diagonal (φ ∘ π) = Matrix.diagonal (φ ∘ π) * M) ∧ Nonempty (convSubalg R π ≃ₗ[R] ({q : Y × Y // π q.1 = π q.2} → R)) ∧ Fintype.card {q : Y × Y // π q.1 = π q.2} = ∑ x : X, (Fintype.card {y : Y // π y = x}) ^ 2 := by sorry

end OMA.S_mo_11275
