import Mathlib

/-!
# Tensor product vs. coproduct for commutative vs. non-commutative algebras

Source: https://mathoverflow.net/q/334307 (comment [2] and comment [0]).

In discussing spectral algebraic geometry over `E₂`-rings (instead of
`E_∞`-rings), comment [2] points out the crucial pitfall that the tensor
product is NOT the coproduct in the category of `E₂`-algebras (just as for
ordinary associative algebras, unlike commutative algebras).

Conventions mapped to Mathlib:
- In `R`-algebras (`[CommRing R]`), for commutative `R`-algebras `A, B`, the
  tensor product `TensorProduct R A B` IS the coproduct (for any commutative
  `R`-algebra `C` and algebra homs `f : A →ₐ[R] C`, `g : B →ₐ[R] C`, there
  exists a UNIQUE `h : TensorProduct R A B →ₐ[R] C` with `h (a ⊗ₜ 1) = f a`
  and `h (1 ⊗ₜ b) = g b`).
- By contrast, in the category of ALL (associative, possibly non-commutative)
  `ℚ`-algebras, `Polynomial ℚ ⊗[ℚ] Polynomial ℚ` is NOT a coproduct of two
  copies of `Polynomial ℚ`: taking `C := FreeAlgebra ℚ (Fin 2)` and the two
  inclusions sending `X ↦ ι 0` and `X ↦ ι 1`, NO `ℚ`-algebra homomorphism
  `h : TensorProduct ℚ (Polynomial ℚ) (Polynomial ℚ) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2)`
  satisfies both `h (X ⊗ₜ 1) = ι 0` and `h (1 ⊗ₜ X) = ι 1`, because images of
  `X ⊗ₜ 1` and `1 ⊗ₜ X` must commute while `ι 0` and `ι 1` do not commute.

Not formalized: `E₂`-ring spectra, `E_k`-modules, or Goerss-Hopkins obstruction
theory.

Credit: @yhay81
-/

namespace OMA.S_mo_334307

universe u v w

theorem main : (∀ {R : Type u} [CommRing R] {A : Type v} {B : Type w} {C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C), ∃! h : TensorProduct R A B →ₐ[R] C, (∀ a : A, h (TensorProduct.tmul R a 1) = f a) ∧ (∀ b : B, h (TensorProduct.tmul R 1 b) = g b)) ∧ (¬ ∃ h : TensorProduct ℚ (Polynomial ℚ) (Polynomial ℚ) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2), h (TensorProduct.tmul ℚ Polynomial.X 1) = FreeAlgebra.ι ℚ 0 ∧ h (TensorProduct.tmul ℚ 1 Polynomial.X) = FreeAlgebra.ι ℚ 1) := by sorry

end OMA.S_mo_334307
