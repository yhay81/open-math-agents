import OMAStatements.S_mo_420211
import Mathlib

open OMA.S_mo_420211

theorem OMA.solution : type_of% @OMA.S_mo_420211.main := by
  constructor
  · intro X _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro γ; ext t; simp [loopRot]
    · intro θ₁ θ₂ γ; ext t; simp only [loopRot, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; congr 1; abel
    · intro θ x; ext t; rfl
    · exact continuous_eval_const 0
    · intro x; rfl
    · intro x; exact ⟨constLoop x, rfl⟩
  · intro R A _ _ _ Δ hΔ2 a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold bvBracket
      rw [mul_comm a b, mul_comm (Δ a) b, mul_comm a (Δ b)]
      ring
    · unfold bvBracket; ring
    · intro h1
      unfold bvBracket
      constructor <;> simp [h1]
    · unfold bvBracket
      rw [map_sub, map_sub, hΔ2 (a * b)]
      ring
