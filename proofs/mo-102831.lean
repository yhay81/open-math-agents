import OMAStatements.S_mo_102831

-- Problem: Congruence action of GL_d(R) on symmetric matrices and Gram map (MathOverflow 102831)
-- Upstream: statements/mo-102831.lean (declaration OMA.S_mo_102831.main)
-- Credit: @yhay81

open Matrix OMA.S_mo_102831 in
theorem OMA.solution : type_of% @OMA.S_mo_102831.main := by
  intro R _ d g g₁ g₂ S M U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hS
    rw [IsSymm, congAct, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  · simp [congAct]
  · simp only [congAct, Units.val_mul, transpose_mul, Matrix.mul_assoc]
  · rw [congAct, det_mul, det_mul, det_transpose]
    ring
  · rw [IsSymm, transpose_mul, transpose_transpose]
  · simp only [congAct, transpose_mul, Matrix.mul_assoc]
  · intro hU
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
