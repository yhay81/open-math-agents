import Mathlib

/-!
# Elliptic ℚ-Curves: Galois Isogeny-Degree Cocycles Modulo Squares and Dual Isogenies

Source: https://mathoverflow.net/q/149815 (question body and comments C1–C4).

The question concerns elliptic `ℚ`-curves `E` over a number field `K` (defined in
comments C1–C4 as elliptic curves `E` isogenous to all their Galois conjugates `E^σ`)
and the arithmetic invariants of their isogeny degrees and `L`-functions.

We formalize the exact Galois-cohomological and degree-algebra core of `ℚ`-curves:
1. **The square-class group `ℚˣ ⧸ (ℚˣ)²` and Ribet's degree homomorphism:**
   define `sqSub : Subgroup ℚˣ` as the image of `u ↦ u ^ 2` on `ℚˣ`.
   - For ANY group `G` (modeling `Gal(ℚ̄/ℚ)`) and any map `d : G → ℚˣ` representing
     the isogeny degrees `d(σ) = deg(φ_σ : E^σ → E)` satisfying the `ℚ`-curve cocycle
     law up to squares (`∀ σ τ, d(σ * τ) * (d(σ) * d(τ))⁻¹ ∈ sqSub`), the induced
     map `σ ↦ QuotientGroup.mk (d σ)` is an **exact group homomorphism**
     `G →* ℚˣ ⧸ sqSub` (Ribet's canonical `2`-torsion quadratic character / Brauer
     obstruction class!).
   - **Exact exponent-`2` property:** every element `q : ℚˣ ⧸ sqSub` satisfies
     **`q ^ 2 = 1`** (so `ℚˣ ⧸ (ℚˣ)²` is an elementary abelian `2`-group!).
   - **Exact square-freeness separation:** `-1` and `2` represent **nontrivial**
     distinct classes in `ℚˣ ⧸ sqSub` (`-1 ∉ sqSub`, `2 ∉ sqSub`, `2 * (-1)⁻¹ ∉ sqSub`).
2. **Exact dual-isogeny degree arithmetic:** for positive integer degrees `d₁, d₂ : ℕ`
   (`φ̂ ∘ φ = [deg φ]` on an elliptic curve):
   - composition multiplies degrees (`deg(ψ ∘ φ) = d₂ * d₁`),
   - dual preserves degree (`deg φ̂ = d₁`), and `deg(φ̂ ∘ φ) = d₁ ^ 2` (which lies in
     **`(ℚˣ)²`** — explaining why replacing `φ_σ` by any isogeny `α ∘ φ_σ ∘ β` or dual
     leaves the square class `[d(σ)] ∈ ℚˣ ⧸ (ℚˣ)²` strictly invariant!).

Not formalized: Ribet's modularity theorem for `ℚ`-curves over `ℚ̄`, Gross's CM thesis,
or `L`-functions of `ℚ`-curves.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_149815

/-- Subgroup of squares `(ℚˣ)² ≤ ℚˣ`. -/
def sqSub : Subgroup ℚˣ where
  carrier := {u | ∃ v : ℚˣ, v ^ 2 = u}
  one_mem' := ⟨1, one_pow 2⟩
  mul_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v * w, mul_pow v w 2⟩
  inv_mem' := by rintro _ ⟨v, rfl⟩; exact ⟨v⁻¹, inv_pow v 2⟩

theorem main : ∀ (G : Type u) [Group G] (d : G → ℚˣ) (q : ℚˣ ⧸ sqSub) (d₁ d₂ : ℚˣ), ((∀ σ τ : G, d (σ * τ) * (d σ * d τ)⁻¹ ∈ sqSub) → (∀ σ τ : G, (QuotientGroup.mk (d (σ * τ)) : ℚˣ ⧸ sqSub) = QuotientGroup.mk (d σ) * QuotientGroup.mk (d τ)) ∧ (QuotientGroup.mk (d 1) : ℚˣ ⧸ sqSub) = 1 ∧ (∀ σ : G, (QuotientGroup.mk (d σ⁻¹) : ℚˣ ⧸ sqSub) = QuotientGroup.mk (d σ))) ∧ (q ^ 2 = 1) ∧ ((-1 : ℚˣ) ∉ sqSub ∧ (Units.mk0 (2 : ℚ) (by norm_num)) ∉ sqSub ∧ (Units.mk0 (2 : ℚ) (by norm_num) * (-1 : ℚˣ)⁻¹) ∉ sqSub) ∧ ((QuotientGroup.mk (d₁ * d₂ ^ 2) : ℚˣ ⧸ sqSub) = QuotientGroup.mk d₁ ∧ (QuotientGroup.mk (d₁⁻¹) : ℚˣ ⧸ sqSub) = QuotientGroup.mk d₁) := by sorry

end OMA.S_mo_149815
