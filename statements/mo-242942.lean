import Mathlib

/-!
# First-Order Thickenings `R / I²`, Conormal Exact Sequence, and Jacobian Invariance (MO 242942)

Source: https://mathoverflow.net/q/242942
Claims live in Question body:
- Question considers a smooth projective curve `C ⊂ X` (ideal `I`), a formal surface `Ŝ ⊂ X̂`
  containing `C`, and approximating `Ŝ` by a surface `S` that coincides with `Ŝ` **up to first
  order** (i.e. modulo `I²`).

Conventions mapped to Mathlib:
- Given a commutative ring `R : Type u` and an ideal `I : Ideal R`:
  1. **Conormal exact sequence**: define `q : (R ⧸ I ^ 2) →+* (R ⧸ I) := Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero)`.
     Then `q` is surjective, `x ∈ RingHom.ker q` iff `x ∈ I.map (Ideal.Quotient.mk (I ^ 2))`,
     `ker q` is square-zero (`∀ x y, q x = 0 → q y = 0 → x * y = 0`), and the induced scalar
     action of `R ⧸ I` on `ker q` (defined by `q r • x := r * x`) is well-defined.
  2. **First-order lifting and equivalence**: every element `f̄ : R ⧸ I ^ 2` with `q f̄ = 0` lifts
     to an element `f ∈ I` with `Ideal.Quotient.mk (I ^ 2) f = f̄`, and two elements `f₁, f₂ ∈ I`
     define the same first-order hypersurface equation (`mk f₁ = mk f₂` in `R ⧸ I ^ 2`) iff
     `f₁ - f₂ ∈ I ^ 2`.
  3. **Invariance of first-order normal/Jacobian data modulo `I²`**: for any `R`-module `M : Type v`
     annihilated by `I` (`∀ r ∈ I, ∀ m : M, r • m = 0`) and any `R`-linear derivation
     `D : R →ₗ[R] M` (`∀ a b, D (a * b) = a • D b + b • D a`), `D` vanishes on `I ^ 2`
     (`∀ x ∈ I ^ 2, D x = 0`). Hence any two lifts `f₁, f₂ : R` satisfying `f₁ - f₂ ∈ I ^ 2`
     satisfy `D f₁ = D f₂`!
  4. **Explicit polynomial witness in `K[x, y, z] = MvPolynomial (Fin 3) K`**: along the curve
     `I = Ideal.span {X 1, X 2}`, the equations `f₁ = X 1` and `f₂ = X 1 + X 1 ^ 2 + X 2 ^ 2`
     have identical images in `R ⧸ I ^ 2` and identical partial derivatives evaluated at `(t, 0, 0)`
     for every `t : K`, whereas `X 1` and `X 2` remain distinct modulo `I ^ 2`.

What is not stated: analytic/algebraic approximation theorems of Artin/Hironaka/Hartshorne or
the self-intersection criterion `C² > 0` on the formal surface `Ŝ`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_242942

/-- First-order quotient `R/I² → R/I` has square-zero kernel equal to the image of `I` (with
well-defined `R/I`-action), first-order lifts exist and are unique modulo `I²`, derivations into
`R/I`-modules vanish on `I²`, and explicit witness in `K[x, y, z]` along `I = (y, z)`. -/
theorem main : (∀ (R : Type u) [CommRing R] (I : Ideal R), let q : (R ⧸ I ^ 2) →+* (R ⧸ I) := Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero); Function.Surjective q ∧ (∀ x : R ⧸ I ^ 2, q x = 0 ↔ ∃ a ∈ I, Ideal.Quotient.mk (I ^ 2) a = x) ∧ (∀ x y : R ⧸ I ^ 2, q x = 0 → q y = 0 → x * y = 0) ∧ (∀ r₁ r₂ x : R ⧸ I ^ 2, q r₁ = q r₂ → q x = 0 → r₁ * x = r₂ * x) ∧ (∀ f₁ f₂ : R, Ideal.Quotient.mk (I ^ 2) f₁ = Ideal.Quotient.mk (I ^ 2) f₂ ↔ f₁ - f₂ ∈ I ^ 2)) ∧ (∀ (R : Type u) [CommRing R] (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M], (∀ r ∈ I, ∀ m : M, r • m = 0) → ∀ (D : R →ₗ[R] M), (∀ a b : R, D (a * b) = a • D b + b • D a) → (∀ x ∈ I ^ 2, D x = 0) ∧ (∀ f₁ f₂ : R, f₁ - f₂ ∈ I ^ 2 → D f₁ = D f₂)) ∧ (∀ (K : Type u) [Field K], let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2}; let f₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 1; let f₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2; let f₃ : MvPolynomial (Fin 3) K := MvPolynomial.X 2; f₁ - f₂ ∈ I ^ 2 ∧ f₁ - f₃ ∉ I ^ 2 ∧ ∀ (j : Fin 3) (t : K), MvPolynomial.eval ![t, 0, 0] (MvPolynomial.pderiv j f₁) = MvPolynomial.eval ![t, 0, 0] (MvPolynomial.pderiv j f₂)) := by sorry

end OMA.S_mo_242942