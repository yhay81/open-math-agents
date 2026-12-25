import OMAStatements.S_mo_245364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245364.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n M z₁ z₂
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
    push_cast
    rfl
  · intro n M z₁ z₂
    have hswap : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ),
        dotProduct u (A.mulVec v) = dotProduct v (A.transpose.mulVec u) := by
      intro A u v
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    constructor
    · intro hsym
      rw [hswap M z₁ z₂, hsym]
    · intro hskew
      have h1 : dotProduct z₁ (M.mulVec z₂) = -dotProduct z₂ (M.mulVec z₁) := by
        rw [hswap M z₁ z₂, hskew, Matrix.neg_mulVec, dotProduct_neg]
      have hself : dotProduct z₁ (M.mulVec z₁) = -dotProduct z₁ (M.mulVec z₁) := by
        conv_lhs => rw [hswap M z₁ z₁]
        rw [hskew, Matrix.neg_mulVec, dotProduct_neg]
      exact ⟨h1, by omega⟩
  · intro q σ
    exact map_ratCast σ q
