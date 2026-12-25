import Mathlib

/-!
# Kähler Forms, Convex Cone Positivity, and Holomorphic Submanifold Pullbacks

Source: https://mathoverflow.net/q/332836 (question body).

The question asks whether smooth nearby fibers of a proper holomorphic submersion
degenerating to a projective or Kähler variety remain Kähler. The foundational property
making projective varieties (and all their complex submanifolds) Kähler is the exact
correspondence between Hermitian positive-definite forms, `J`-invariant real metrics `g`,
and nondegenerate `J`-invariant skew-symmetric Kähler `(1,1)`-forms `ω(u, v) = g(J u, v)`,
together with convex-cone positivity and strict positivity under pullback along any
holomorphic immersion (such as the inclusion of a projective subvariety into `ℂℙⁿ`).

We formalize over `ℂⁿ` (`Fin n → ℂ`) with standard Hermitian inner product `H(u, v) = ∑ conj(u_i) v_i`
and complex structure `J u = i • u`:
1. **Metric & Kähler form decomposition `H(u, v) = g(u, v) - i ω(u, v)`:**
   for any Hermitian positive-definite matrix `M` (`Mᴴ = M` and `∀ u ≠ 0, 0 < Re ⟨u, M u⟩`):
   - `g_M(u, v) = Re ⟨u, M v⟩` is **symmetric**, **positive definite**, and **`J`-invariant**
     (`g_M(i u, i v) = g_M(u, v)`),
   - `ω_M(u, v) = -Im ⟨u, M v⟩` is **skew-symmetric**, **`J`-invariant**, and satisfies
     the exact **Kähler compatibility** `ω_M(u, i v) = g_M(u, v)` and `ω_M(u, i u) > 0`
     for all `u ≠ 0`!
2. **Convex cone of Kähler forms:** for any `c₁, c₂ > 0` and positive-definite Hermitian
   matrices `M₁, M₂`, the positive linear combination `c₁ • M₁ + c₂ • M₂` is strictly
   Hermitian positive definite (hence `c₁ ω₁ + c₂ ω₂` is a Kähler form)!
3. **Pullback along any injective `ℂ`-linear (holomorphic immersion) map `f : ℂᵐ →ₗ[ℂ] ℂⁿ`:**
   the pulled-back form `f* ω_M (u, v) = ω_M (f u, f v)` satisfies `f* ω_M (u, i u) > 0`
   for all `u ≠ 0` and preserves both skew-symmetry and `J`-invariance — proving every
   holomorphic submanifold (and projective variety) inherits a Kähler form!
4. **Explicit `Fubini–Study` model matrix** `M = I` satisfies `ω_I(u, i u) = ∑ ‖u_k‖² > 0`,
   and **non-holomorphic counterexample**: complex conjugation `u ↦ conj u` **reverses**
   the Kähler form (`ω_I(conj u, conj v) = -ω_I(u, v)`), failing positivity on `u = (1, 0)`!

Not formalized: Kodaira–Spencer stability of Kähler metrics, Moishezon manifolds, or
deformations of singular complex-analytic spaces.

Credit: @yhay81
-/

namespace OMA.S_mo_332836

/-- Hermitian sesquilinear pairing `⟨u, M v⟩ = ∑ conj(u_j) (M v)_j` on `ℂⁿ`. -/
def hermPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, star (u j) * (M.mulVec v j)

/-- Associated real Riemannian metric `g_M(u, v) = Re ⟨u, M v⟩`. -/
def kahlerG {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℝ :=
  (hermPair M u v).re

/-- Associated Kähler `(1,1)`-form `ω_M(u, v) = Im ⟨u, M v⟩` (so `H = g + i ω` and `ω(u, i u) = g(u, u)`). -/
def kahlerW {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℝ :=
  (hermPair M u v).im

/-- Positive-definite Hermitian matrix condition. -/
def IsHermPosDef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  M.conjTranspose = M ∧ ∀ u : Fin n → ℂ, u ≠ 0 → 0 < kahlerG M u u

theorem main : ∀ (n m : ℕ) (M M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) (c₁ c₂ : ℝ) (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (w₁ w₂ : Fin m → ℂ), (IsHermPosDef M → kahlerG M u v = kahlerG M v u ∧ kahlerW M u v = -kahlerW M v u ∧ kahlerG M (Complex.I • u) (Complex.I • v) = kahlerG M u v ∧ kahlerW M (Complex.I • u) (Complex.I • v) = kahlerW M u v ∧ kahlerW M u (Complex.I • v) = kahlerG M u v ∧ (u ≠ 0 → 0 < kahlerW M u (Complex.I • u))) ∧ (IsHermPosDef M₁ → IsHermPosDef M₂ → 0 < c₁ → 0 < c₂ → IsHermPosDef ((c₁ : ℂ) • M₁ + (c₂ : ℂ) • M₂)) ∧ (IsHermPosDef M → Function.Injective f → kahlerW M (f w₁) (f w₂) = -kahlerW M (f w₂) (f w₁) ∧ kahlerW M (f (Complex.I • w₁)) (f (Complex.I • w₂)) = kahlerW M (f w₁) (f w₂) ∧ (w₁ ≠ 0 → 0 < kahlerW M (f w₁) (f (Complex.I • w₁)))) ∧ IsHermPosDef (1 : Matrix (Fin n) (Fin n) ℂ) ∧ (kahlerW (1 : Matrix (Fin n) (Fin n) ℂ) (fun j => star (u j)) (fun j => star (v j)) = -kahlerW (1 : Matrix (Fin n) (Fin n) ℂ) u v) := by sorry

end OMA.S_mo_332836
