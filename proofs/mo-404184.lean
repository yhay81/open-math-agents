import OMAStatements.S_mo_404184
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_404184

theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  refine ⟨?_, ?_, ?_⟩
  · intro d
    constructor
    · intro h a b
      exact (sub_eq_zero.mp (h a b)).symm
    · intro h a b
      simp only [gerstenhaber10, h a b, sub_self]
  · intro d₁ d₂ h₁ h₂ a b
    have hd₁ : ∀ x y, d₁ (m x y) = m (d₁ x) y + m x (d₁ y) := fun x y =>
      (sub_eq_zero.mp (h₁ x y)).symm
    have hd₂ : ∀ x y, d₂ (m x y) = m (d₂ x) y + m x (d₂ y) := fun x y =>
      (sub_eq_zero.mp (h₂ x y)).symm
    simp only [gerstenhaber10, commBracket, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sub, LinearMap.sub_apply]
    rw [hd₂ a b, map_add, hd₁ (d₂ a) b, hd₁ a (d₂ b),
        hd₁ a b, map_add, hd₂ (d₁ a) b, hd₂ a (d₁ b)]
    abel
  · intro d₁ d₂ d₃
    ext x
    simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_sub]
    abel
