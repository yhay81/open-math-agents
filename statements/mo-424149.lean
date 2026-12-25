import Mathlib

/-!
# Formal Deformations of K3 Surfaces over Dual Numbers and Polarized Dimension 19 vs 20

Source: https://mathoverflow.net/q/424149 (question body and comments C1–C8).

The question asks about moduli stacks of algebraic surfaces and formal neighborhoods
`D_{ℳ, X}(k[ε]/(ε²))` over local Artin rings, and comments C1–C8 contrast the
**20-dimensional** unpolarized first-order deformation space `H¹(X, T_X)` of a K3 surface
with the **19-dimensional** locus preserving a nonzero polarization class `h ∈ H^{1,1}(X)`.

We formalize the exact Artinian-ring and linear-algebraic deformation theory:
1. **Local Artin ring `DualNumber k = k[ε]/(ε²)`** over any field `k`:
   - `ε ≠ 0` and `ε ^ 2 = 0` (`TrivSqZeroExt.inr 1`),
   - **exact unit criterion (local ring):** `IsUnit z ↔ z.fst ≠ 0` (so the non-units form
     precisely the maximal ideal `(ε) = {z | z.fst = 0}`!),
   - **exact `k`-dimension:** `Module.finrank k (DualNumber k) = 2`,
   - **exact exponential homomorphism** `expEps t = (1, t)` (`1 + t ε`):
     `expEps 0 = 1` and `expEps (s + t) = expEps s * expEps t` (infinitesimal 1-parameter
     group inside `(k[ε]/(ε²))ˣ`!),
   - **exact derivation correspondence:** for any `k`-linear map `D : k → k`, the lift
     `x ↦ (x, D x)` preserves multiplication **iff** `D` satisfies the Leibniz rule
     `D (x * y) = x * D y + D x * y`!
2. **Exact polarized vs unpolarized K3 tangent dimension (`19` vs `20`):**
   for any field `k` and ANY nonzero linear functional `ℓ : (Fin 20 → k) →ₗ[k] k`
   (representing the pairing `α ↦ ⟨h, α⟩` with a primitive polarization `h` on the
   `20`-dimensional space `H¹(X, T_X) ≅ H^{1,1}(X)`):
   - **`Module.finrank k (LinearMap.ker ℓ) = 19`**,
   - **`Module.finrank k (Fin 20 → k) = 20`** (`dim H¹(T_X) - dim (h⊥) = 1`, exact codimension-1
     obstruction to keeping `h` of type `(1, 1)`!).

Not formalized: Artin's representability / algebraicity criteria, Kodaira–Spencer theory
on complex manifolds, or Bingener–Buchweitz analytic moduli stacks.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_424149

/-- Infinitesimal exponential `1 + t ε` in `DualNumber k = k[ε]/(ε²)`. -/
def expEps {k : Type u} [Field k] (t : k) : DualNumber k :=
  (1, t)

theorem main : ∀ (k : Type u) [Field k] (z : DualNumber k) (s t : k) (D : k → k) (ℓ : (Fin 20 → k) →ₗ[k] k), (DualNumber.eps (R := k) ≠ 0 ∧ (DualNumber.eps (R := k)) ^ 2 = 0) ∧ (IsUnit z ↔ z.fst ≠ 0) ∧ (Module.finrank k (DualNumber k) = 2) ∧ (expEps (0 : k) = 1 ∧ expEps (s + t) = expEps s * expEps t) ∧ ((∀ a b : k, (TrivSqZeroExt.inl (a * b) + TrivSqZeroExt.inr (D (a * b)) : DualNumber k) = (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)) * (TrivSqZeroExt.inl b + TrivSqZeroExt.inr (D b))) ↔ (∀ a b : k, D (a * b) = a * D b + b * D a)) ∧ (ℓ ≠ 0 → Module.finrank k (LinearMap.ker ℓ) = 19 ∧ Module.finrank k (Fin 20 → k) = 20) := by sorry

end OMA.S_mo_424149
