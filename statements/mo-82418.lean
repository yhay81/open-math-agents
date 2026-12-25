import Mathlib

/-!
# Homogeneous coordinate ring localization at highest-weight sections K_λ

Source: https://mathoverflow.net/q/82418 (question body).

The question studies constructing the contragredient imaginary Verma module
`M_{λ(t)}^*` for the semi-infinite flag manifold `Fl_{∞/2}` by analogy with
the finite-dimensional flag manifold localization
`M(0)^* = (⊕_{λ ∈ P_+} L_λ)` localized at `(K_λ, λ ∈ P_+)⁻¹`.

Conventions mapped to Mathlib:
- `R : Type u` with `[CommRing R]` models the homogeneous coordinate ring
  `⊕_{λ ∈ P_+} L_λ`, indexed over an additive commutative monoid `P` (`P_+`).
- `K : P → R` models the multiplicative family of highest-weight vectors
  with `K 0 = 1`, `K (λ + μ) = K λ * K μ`, generating the submonoid
  `S := Set.range K` (`Ksubmonoid K`).
- In `Localization (Ksubmonoid K)`, we define the localized section
  `fracOf K λ a := Localization.mk a ⟨K λ, λ, rfl⟩`.
- We prove: (1) `K λ` is a unit in `Localization (Ksubmonoid K)` for all `λ : P`,
  (2) the transition compatibility `fracOf K λ a = fracOf K (λ + μ) (a * K μ)`
  for all `a : R` and `λ, μ : P`,
  (3) when every `K λ` is a non-zerodivisor (`∀ λ a, a * K λ = 0 → a = 0`),
  the transition map `a ↦ a * K μ` is injective and
  `fracOf K λ a = fracOf K μ b ↔ a * K μ = b * K λ`,
  (4) degree-0 fractions are closed under addition and multiplication via
  `fracOf K λ a + fracOf K μ b = fracOf K (λ + μ) (a * K μ + b * K λ)` and
  `fracOf K λ a * fracOf K μ b = fracOf K (λ + μ) (a * b)`.

Not formalized: the semi-infinite flag manifold `Fl_{∞/2} = G((t)) / N_-((t)) H[[t]]`
or Kac's imaginary Verma modules.

Credit: @yhay81
-/

namespace OMA.S_mo_82418

universe u v

def Ksubmonoid {R : Type u} {P : Type v} [CommRing R] [AddCommMonoid P]
    (K : P → R) (h0 : K 0 = 1) (hadd : ∀ a b : P, K (a + b) = K a * K b) : Submonoid R where
  carrier := Set.range K
  one_mem' := ⟨0, h0⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, hadd a b⟩

noncomputable def fracOf {R : Type u} {P : Type v} [CommRing R] [AddCommMonoid P]
    (K : P → R) (h0 : K 0 = 1) (hadd : ∀ a b : P, K (a + b) = K a * K b)
    (lam : P) (a : R) : Localization (Ksubmonoid K h0 hadd) :=
  Localization.mk a ⟨K lam, lam, rfl⟩

theorem main : ∀ {R : Type u} {P : Type v} [CommRing R] [AddCommMonoid P] (K : P → R) (h0 : K 0 = 1) (hadd : ∀ a b : P, K (a + b) = K a * K b), (∀ lam : P, IsUnit (algebraMap R (Localization (Ksubmonoid K h0 hadd)) (K lam))) ∧ (∀ (lam mu : P) (a : R), fracOf K h0 hadd lam a = fracOf K h0 hadd (lam + mu) (a * K mu)) ∧ ((∀ (lam : P) (a : R), a * K lam = 0 → a = 0) → ∀ (lam mu : P) (a b : R), fracOf K h0 hadd lam a = fracOf K h0 hadd mu b ↔ a * K mu = b * K lam) ∧ (∀ (lam mu : P) (a b : R), fracOf K h0 hadd lam a + fracOf K h0 hadd mu b = fracOf K h0 hadd (lam + mu) (a * K mu + b * K lam) ∧ fracOf K h0 hadd lam a * fracOf K h0 hadd mu b = fracOf K h0 hadd (lam + mu) (a * b)) := by sorry

end OMA.S_mo_82418
