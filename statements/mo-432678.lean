import Mathlib

/-!
# Kummer Exact Sequence Diagram Chase and `ℓ^n`-Torsion Functoriality

Source: https://mathoverflow.net/questions/432678 (question body using the
Kummer sequence diagram to deduce `Pic(U)_tor → Pic(Û)_tor` isomorphism from
injectivity of `Br'(U)_tor → Br'(Û)_tor`).

1. Commutative square injectivity chase: given additive homomorphisms
   `f₁ : A₁ →+ B₁`, `f₂ : A₂ →+ B₂`, `ι₁ : A₁ →+ A₂`, `ι₂ : B₁ →+ B₂` with
   `f₂ ∘ ι₁ = ι₂ ∘ f₁`, if `f₁` and `ι₂` are injective, then `ι₁` is injective!
2. `ℓ^n`-torsion subgroup and restriction: for any additive commutative group
   `A` and `m : ℕ`, `A[m] := {a : A | m • a = 0}` is an `AddSubgroup A`; any
   `φ : A →+ B` restricts to `A[m] →+ B[m]`; if `φ` is injective on torsion
   elements then every restriction `A[m] →+ B[m]` (`1 ≤ m`) is injective!
3. Monotonicity: `m ∣ k → A[m] ≤ A[k]` (so `A[ℓ^n] ≤ A[ℓ^{n+1}]` is a direct
   system whose union is the `ℓ`-primary torsion subgroup!).

What is not formalized: injectivity of `Br'(Spec A \ V(I))_tor → Br'(Spec Â \ V(Î))_tor`
for a flat finite-type algebra `A` over a Henselian DVR `R`.

Credit: @yhay81
-/

namespace OMA.S_mo_432678

theorem main : (∀ (A₁ A₂ B₁ B₂ : Type) [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂] (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (ι₁ : A₁ →+ A₂) (ι₂ : B₁ →+ B₂), f₂.comp ι₁ = ι₂.comp f₁ → Function.Injective f₁ → Function.Injective ι₂ → Function.Injective ι₁) ∧ (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (m k : ℕ), let Tm : AddSubgroup A := { carrier := {a | m • a = 0}, add_mem' := fun {a b} ha hb ↦ by change m • (a + b) = 0; rw [nsmul_add, ha, hb, add_zero], zero_mem' := by simp, neg_mem' := fun {a} ha ↦ by change m • (-a) = 0; rw [smul_neg, ha, neg_zero] }; (∀ a ∈ Tm, m • φ a = 0) ∧ (m ∣ k → ∀ a ∈ Tm, k • a = 0) ∧ (1 ≤ m → (∀ a : A, (∃ r : ℕ, 1 ≤ r ∧ r • a = 0) → φ a = 0 → a = 0) → ∀ a ∈ Tm, φ a = 0 → a = 0)) := by sorry

end OMA.S_mo_432678
