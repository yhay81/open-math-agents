import Mathlib

/-!
# Group von Neumann Algebra `LΓ`: Factor Criterion (ICC), Trace, and Involutory Antiautomorphism (MO 345844)

Source: https://mathoverflow.net/q/345844
Claims live in the Question body:
- "The group von Neumann algebra `LΓ` is a factor if and only if the group `Γ` is ICC (i.e.
  infinite conjugacy class property)."
- "`LΓ` is anti-isomorphic to itself" and in fact "has an involutory antiautomorphism" (induced
  by `g ↦ g⁻¹` on `Γ`).
- Together with the faithful normal tracial state `τ(T) = ⟨δ_1, T δ_1⟩` (making `LΓ` a finite
  factor, and a `II₁` factor when `Γ` is infinite ICC).

Conventions mapped to Mathlib:
- For any group `Γ : Type u`, let `H := lp (fun _ : Γ => ℂ) 2` be the Hilbert space `ℓ²(Γ)`.
- Define the unitary left and right regular representations `leftReg Γ g : H →L[ℂ] H`
  (`(λ(g) f)(k) = f(g⁻¹ * k)`) and `rightReg Γ g : H →L[ℂ] H` (`(ρ(g) f)(k) = f(k * g)`).
- Define the group von Neumann algebra `groupVN Γ : Subalgebra ℂ (H →L[ℂ] H)` as the commutant
  `{ T | ∀ h : Γ, T.comp (rightReg Γ h) = (rightReg Γ h).comp T }`.
- Define `IsICC Γ := ∀ g : Γ, g ≠ 1 → Set.Infinite { k : Γ | ∃ h : Γ, h * g * h⁻¹ = k }`.
- Define the tracial functional `vnTrace Γ T := inner ℂ (lp.single 2 1 (1 : ℂ)) (T (lp.single 2 1 (1 : ℂ)))`.
- Define the `ℂ`-linear involutory antiautomorphism `vnAnti Γ T := conjIso ∘ T.adjoint ∘ conjIso`,
  where `(conjIso f)(k) = star (f k)`.
- We prove for every group `Γ : Type u`:
  1. `leftReg Γ g ∈ groupVN Γ` for all `g : Γ`.
  2. **Factor criterion**: `(∀ T ∈ groupVN Γ, (∀ S ∈ groupVN Γ, T * S = S * T) → ∃ c : ℂ, T = c • 1) ↔ IsICC Γ`.
  3. **Faithful tracial state**: `vnTrace Γ 1 = 1`, `∀ T₁ T₂ ∈ groupVN Γ, vnTrace Γ (T₁ * T₂) = vnTrace Γ (T₂ * T₁)`,
     `∀ T ∈ groupVN Γ, (vnTrace Γ (T.adjoint * T)).re ≥ 0`, and
     `∀ T ∈ groupVN Γ, vnTrace Γ (T.adjoint * T) = 0 → T = 0`.
  4. **Involutory antiautomorphism**: `vnAnti Γ` preserves `groupVN Γ`, is `ℂ`-linear, satisfies
     `vnAnti Γ 1 = 1`, `vnAnti Γ (T₁ * T₂) = vnAnti Γ T₂ * vnAnti Γ T₁`, `vnAnti Γ (vnAnti Γ T) = T`,
     `vnAnti Γ (leftReg Γ g) = leftReg Γ g⁻¹`, and `vnTrace Γ (vnAnti Γ T) = vnTrace Γ T`.

What is not stated: infinite-dimensionality / Murray–von Neumann type `II₁` projection lattice
classification, or the Sakai/Connes/Jones/Ioana/Boutonnet non-group `II₁` factor constructions.

Credit: @yhay81
-/

namespace OMA.S_mo_345844

open scoped ComplexOrder

universe u

/-- Left regular representation `λ(g)` on `ℓ²(Γ)`, given by `(λ(g) f)(k) = f(g⁻¹ * k)`. -/
noncomputable def leftReg (Γ : Type u) [Group Γ] (g : Γ) :
    lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  let L : lp (fun _ : Γ => ℂ) 2 →ₗ[ℂ] lp (fun _ : Γ => ℂ) 2 :=
    { toFun := fun f => ⟨fun k => f (g⁻¹ * k), by
        have hm : Memℓp (f : Γ → ℂ) 2 := lp.memℓp f
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
        change Memℓp (fun k => f (g⁻¹ * k)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        exact (Equiv.mulLeft g⁻¹).summable_iff.mpr hm⟩
      map_add' := fun f₁ f₂ => by ext k; rfl
      map_smul' := fun c f => by ext k; rfl }
  LinearMap.mkContinuous L 1 (fun f => by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [one_mul, lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
    apply le_of_eq
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖f k‖ ^ (2 : ENNReal).toReal))

/-- Right regular representation `ρ(g)` on `ℓ²(Γ)`, given by `(ρ(g) f)(k) = f(k * g)`. -/
noncomputable def rightReg (Γ : Type u) [Group Γ] (g : Γ) :
    lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  let R : lp (fun _ : Γ => ℂ) 2 →ₗ[ℂ] lp (fun _ : Γ => ℂ) 2 :=
    { toFun := fun f => ⟨fun k => f (k * g), by
        have hm : Memℓp (f : Γ → ℂ) 2 := lp.memℓp f
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
        change Memℓp (fun k => f (k * g)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        exact (Equiv.mulRight g).summable_iff.mpr hm⟩
      map_add' := fun f₁ f₂ => by ext k; rfl
      map_smul' := fun c f => by ext k; rfl }
  LinearMap.mkContinuous R 1 (fun f => by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [one_mul, lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
    apply le_of_eq
    congr 1
    exact (Equiv.mulRight g).tsum_eq (fun k => ‖f k‖ ^ (2 : ENNReal).toReal))

/-- The group von Neumann algebra `LΓ = ρ(Γ)' ⊆ B(ℓ²(Γ))`. -/
noncomputable def groupVN (Γ : Type u) [Group Γ] :
    Subalgebra ℂ (lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) where
  carrier := { T | ∀ h : Γ, T.comp (rightReg Γ h) = (rightReg Γ h).comp T }
  one_mem' _ := rfl
  mul_mem' {T₁ T₂} h₁ h₂ h := by
    change T₁.comp (T₂.comp (rightReg Γ h)) = (rightReg Γ h).comp (T₁.comp T₂)
    rw [h₂ h, ← ContinuousLinearMap.comp_assoc, h₁ h, ContinuousLinearMap.comp_assoc]
  zero_mem' _ := by ext f k; simp
  add_mem' {T₁ T₂} h₁ h₂ h := by
    change (T₁ + T₂).comp (rightReg Γ h) = (rightReg Γ h).comp (T₁ + T₂)
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h₁ h, h₂ h]
  algebraMap_mem' c h := by ext f k; simp

/-- Infinite conjugacy class (ICC) property: every non-identity element has infinite conjugacy class. -/
def IsICC (Γ : Type u) [Group Γ] : Prop :=
  ∀ g : Γ, g ≠ 1 → Set.Infinite { k : Γ | ∃ h : Γ, h * g * h⁻¹ = k }

/-- Canonical tracial vector state `τ(T) = ⟨δ_1, T δ_1⟩` on `B(ℓ²(Γ))`. -/
noncomputable def vnTrace (Γ : Type u) [Group Γ] [DecidableEq Γ]
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) : ℂ :=
  inner ℂ (lp.single 2 (1 : Γ) (1 : ℂ)) (T (lp.single 2 (1 : Γ) (1 : ℂ)))

/-- Pointwise complex conjugation on `ℓ²(Γ)` as a conjugate-linear continuous map. -/
noncomputable def conjL2 (Γ : Type u) [Group Γ] :
    lp (fun _ : Γ => ℂ) 2 →L⋆[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  let C : lp (fun _ : Γ => ℂ) 2 →ₛₗ[starRingEnd ℂ] lp (fun _ : Γ => ℂ) 2 :=
    { toFun := fun f => ⟨fun k => star (f k), by
        have hm : Memℓp (f : Γ → ℂ) 2 := lp.memℓp f
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
        change Memℓp (fun k => star (f k)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        simpa using hm⟩
      map_add' := fun f₁ f₂ => by ext k; exact map_add (starRingEnd ℂ) (f₁ k) (f₂ k)
      map_smul' := fun c f => by ext k; exact map_mul (starRingEnd ℂ) c (f k) }
  LinearMap.mkContinuous C 1 (fun f => by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [one_mul, lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
    apply le_of_eq
    simp [C])

/-- Canonical `ℂ`-linear involutory antiautomorphism `α(T) = conjL2 ∘ T* ∘ conjL2` of `B(ℓ²(Γ))`. -/
noncomputable def vnAnti (Γ : Type u) [Group Γ]
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  (conjL2 Γ).comp (T.adjoint.comp (conjL2 Γ))

/-- For every group `Γ`: `LΓ` contains `λ(Γ)`, is a factor iff `Γ` is ICC, carries the faithful
tracial state `τ(T) = ⟨δ_1, T δ_1⟩`, and carries the `ℂ`-linear involutory antiautomorphism
`vnAnti Γ` sending `λ(g) ↦ λ(g⁻¹)` and preserving `τ`. -/
theorem main : ∀ (Γ : Type u) [Group Γ] [DecidableEq Γ], (∀ g : Γ, leftReg Γ g ∈ groupVN Γ) ∧ ((∀ T ∈ groupVN Γ, (∀ S ∈ groupVN Γ, T * S = S * T) → ∃ c : ℂ, T = c • 1) ↔ IsICC Γ) ∧ vnTrace Γ 1 = 1 ∧ (∀ T₁ ∈ groupVN Γ, ∀ T₂ ∈ groupVN Γ, vnTrace Γ (T₁ * T₂) = vnTrace Γ (T₂ * T₁)) ∧ (∀ T ∈ groupVN Γ, 0 ≤ (vnTrace Γ (T.adjoint * T)).re ∧ (vnTrace Γ (T.adjoint * T) = 0 → T = 0)) ∧ (∀ T ∈ groupVN Γ, vnAnti Γ T ∈ groupVN Γ ∧ vnAnti Γ (vnAnti Γ T) = T ∧ vnTrace Γ (vnAnti Γ T) = vnTrace Γ T) ∧ (∀ T₁ T₂ : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2, vnAnti Γ (T₁ * T₂) = vnAnti Γ T₂ * vnAnti Γ T₁) ∧ (∀ (c : ℂ) (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2), vnAnti Γ (c • T) = c • vnAnti Γ T) ∧ (∀ g : Γ, vnAnti Γ (leftReg Γ g) = leftReg Γ g⁻¹) := by sorry

end OMA.S_mo_345844
