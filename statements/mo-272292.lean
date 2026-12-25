import Mathlib

/-!
# Wolpert's Magic Formula: Weil–Petersson Symplectic Form in Fenchel–Nielsen Coordinates

Source: https://mathoverflow.net/q/272292 (question body and comments C1–C5).

The question asks about parametrizations of the moduli space `ℳ_{g,n}` of genus-`g`
Riemann surfaces with `n` boundary components/punctures, and comments C2–C4 highlight
**Wolpert's magic formula** `ω_{WP} = ∑_{i=1}^{3g-3+n} dℓ_i ∧ dτ_i` in Fenchel–Nielsen
length–twist coordinates `(ℓ_i, τ_i)` and its invariance under Dehn twists / the mapping
class group.

We formalize the exact symplectic geometry of Wolpert's 2-form and `ℳ_{g,n}` dimensions:
1. **Wolpert's symplectic 2-form `ω_{WP}(u, v) = ∑_{i=1}^m (u.1 i * v.2 i - u.2 i * v.1 i)`**
   on tangent vectors `u, v ∈ (Fin m → ℝ) × (Fin m → ℝ)`:
   - **skew-symmetry and alternating property:** `ω(v, u) = -ω(u, v)` and `ω(u, u) = 0`,
   - **bilinearity** in both arguments (`add` and `smul`),
   - **exact non-degeneracy (symplectic manifold axiom!):**
     **`(∀ v, ω(u, v) = 0) ↔ u = 0`**!
   - **exact Dehn-twist symplectomorphism invariance:** for ANY shear parameters
     `c : Fin m → ℝ`, the Fenchel–Nielsen twist map `fnTwist c (ℓ, τ) = (ℓ, τ + c * ℓ)`
     (in particular `c_i = 1`, the full Dehn twist `τ_i ↦ τ_i + ℓ_i`!) preserves
     **`ω_{WP}` identically**: **`ω_{WP}(fnTwist c u, fnTwist c v) = ω_{WP}(u, v)`**!
   - **exact unit Jacobian determinant (Liouville volume preservation):** every `2 × 2`
     Dehn-twist shear `[[1, 0], [c, 1]]` has **`det = 1`** (preserving `dℓ ∧ dτ`!) and
     satisfies the group law `shear c₁ * shear c₂ = shear (c₁ + c₂)` (generating the
     `ℤ`-action of a Dehn twist!).
2. **Exact dimension of Teichmüller / moduli space `ℳ_{g,n}`:**
   for any `(g, n)` with `2g - 2 + n > 0` (hyperbolic stability condition!):
   - `m = 3g - 3 + n` pairs of pants curves (`dim_ℂ ℳ_{g,n} = 3g - 3 + n`),
   - `dim_ℝ ℳ_{g,n} = 2 * m = 6g - 6 + 2n` (matching `3 * (-χ(Σ_{g,n})) - n`!),
   - exact classic cases: pair of pants `(0, 3) ↦ m = 0`, once-punctured torus `(1, 1) ↦ m = 1`,
     four-punctured sphere `(0, 4) ↦ m = 1`, closed genus-2 surface `(2, 0) ↦ m = 3`!

Not formalized: Mirzakhani's recursive volume integration, McShane's identity, or the
Weil–Petersson curvature computation proving Wolpert's formula on Teichmüller space.

Credit: @yhay81
-/

namespace OMA.S_mo_272292

/-- Wolpert's Weil–Petersson symplectic 2-form `∑ (dℓ_i ∧ dτ_i)` in Fenchel–Nielsen coords. -/
def wpSymp {m : ℕ} (u v : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  ∑ i : Fin m, (u.1 i * v.2 i - u.2 i * v.1 i)

/-- Fenchel–Nielsen Dehn-twist shear `(ℓ_i, τ_i) ↦ (ℓ_i, τ_i + c_i * ℓ_i)`. -/
def fnTwist {m : ℕ} (c : Fin m → ℝ) (u : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (u.1, fun i => u.2 i + c i * u.1 i)

/-- `2 × 2` Dehn-twist shear matrix `[[1, 0], [c, 1]]`. -/
def shearMat (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![c, 1]]

/-- Complex dimension `3g - 3 + n` of `ℳ_{g,n}` (for `2g - 2 + n > 0`). -/
def moduliDimC (g n : ℕ) : ℤ := 3 * (g : ℤ) - 3 + (n : ℤ)

theorem main : ∀ (m g n : ℕ) (u v w : (Fin m → ℝ) × (Fin m → ℝ)) (r c₀ c₁ c₂ : ℝ) (c : Fin m → ℝ), (wpSymp v u = -wpSymp u v ∧ wpSymp u u = 0) ∧ (wpSymp (u + v) w = wpSymp u w + wpSymp v w ∧ wpSymp (r • u) v = r * wpSymp u v) ∧ ((∀ v', wpSymp u v' = 0) ↔ u = 0) ∧ (wpSymp (fnTwist c u) (fnTwist c v) = wpSymp u v) ∧ ((shearMat c₀).det = 1 ∧ shearMat c₁ * shearMat c₂ = shearMat (c₁ + c₂)) ∧ ((1 : ℤ) ≤ 2 * (g : ℤ) - 2 + (n : ℤ) → 0 ≤ moduliDimC g n ∧ 2 * moduliDimC g n = 6 * (g : ℤ) - 6 + 2 * (n : ℤ)) ∧ (moduliDimC 0 3 = 0 ∧ moduliDimC 1 1 = 1 ∧ moduliDimC 0 4 = 1 ∧ moduliDimC 2 0 = 3) := by sorry

end OMA.S_mo_272292
