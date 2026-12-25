import OMAStatements.S_mo_412607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412607.main := by
  constructor
  · intro G _ Γ K γ
    change QuotientGroup.mk ((γ : G) * 1) = (QuotientGroup.mk (1 : G) : G ⧸ K) ↔ (γ : G) ∈ K
    rw [mul_one, QuotientGroup.eq]
    simp
  · intro n
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro M
      apply Units.ext
      simp [Matrix.transpose_transpose]
    · intro M N
      apply Units.ext
      change (N.inv * M.inv).transpose = M.inv.transpose * N.inv.transpose
      exact Matrix.transpose_mul N.inv M.inv
    · intro M
      constructor
      · intro h
        have hv : M.inv.transpose = M.val := congrArg Units.val h
        calc M.val.transpose * M.val
            = (M.inv.transpose).transpose * M.val := by rw [hv]
          _ = M.inv * M.val := by rw [Matrix.transpose_transpose]
          _ = 1 := M.inv_val
      · intro h
        apply Units.ext
        change M.inv.transpose = M.val
        have h1 : M.val.transpose = M.inv := by
          calc M.val.transpose = M.val.transpose * (M.val * M.inv) := by rw [M.val_inv, mul_one]
            _ = (M.val.transpose * M.val) * M.inv := (Matrix.mul_assoc _ _ _).symm
            _ = M.inv := by rw [h, one_mul]
        calc M.inv.transpose = (M.val.transpose).transpose := by rw [h1]
          _ = M.val := Matrix.transpose_transpose M.val
