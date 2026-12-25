import OMAStatements.S_mo_220848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220848.main := by
  constructor
  · intro M mul₁ mul₂ e hu hint
    have heq : ∀ a b : M, mul₁ a b = mul₂ a b := by
      intro a b
      calc mul₁ a b = mul₁ (mul₂ a e) (mul₂ e b) := by
              rw [(hu a).2.2.2, (hu b).2.2.1]
        _ = mul₂ (mul₁ a e) (mul₁ e b) := (hint a e e b).symm
        _ = mul₂ a b := by rw [(hu a).2.1, (hu b).1]
    have hcomm : ∀ a b : M, mul₁ a b = mul₁ b a := by
      intro a b
      calc mul₁ a b = mul₁ (mul₂ e a) (mul₂ b e) := by
              rw [(hu a).2.2.1, (hu b).2.2.2]
        _ = mul₂ (mul₁ e b) (mul₁ a e) := (hint e b a e).symm
        _ = mul₂ b a := by rw [(hu b).1, (hu a).2.1]
        _ = mul₁ b a := (heq b a).symm
    have hassoc : ∀ a b c : M, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c) := by
      intro a b c
      calc mul₁ (mul₁ a b) c = mul₂ (mul₁ a b) (mul₁ e c) := by
              rw [heq, (hu c).1]
        _ = mul₁ (mul₂ a e) (mul₂ b c) := hint a b e c
        _ = mul₁ a (mul₁ b c) := by rw [(hu a).2.2.2, ← heq]
    exact ⟨fun a b => ⟨heq a b, hcomm a b⟩, hassoc⟩
  · intro R _ m n k A B C D x
    refine ⟨Matrix.transpose_mul A B, Matrix.transpose_transpose A, ?_,
      Matrix.trace_mul_comm C D⟩
    intro i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
