import OMAStatements.S_mo_499183
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem OMA.solution : type_of% @OMA.S_mo_499183.main := by
  intro R _ r s
  let toGL : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R →
      Matrix.GeneralLinearGroup (Fin r ⊕ Fin s) R :=
    fun p => {
      val := Matrix.fromBlocks p.1.val 0 0 p.2.val
      inv := Matrix.fromBlocks p.1.inv 0 0 p.2.inv
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        simp [p.1.val_inv, p.2.val_inv, Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        simp [p.1.inv_val, p.2.inv_val, Matrix.fromBlocks_one]
    }
  let φ : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R →*
      Matrix.GeneralLinearGroup (Fin r ⊕ Fin s) R := {
    toFun := toGL
    map_one' := by
      apply Units.ext
      change Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 (1 : Matrix (Fin s) (Fin s) R) = 1
      exact Matrix.fromBlocks_one
    map_mul' := fun p q => by
      apply Units.ext
      change Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val) =
        Matrix.fromBlocks p.1.val 0 0 p.2.val * Matrix.fromBlocks q.1.val 0 0 q.2.val
      rw [Matrix.fromBlocks_multiply]
      simp
  }
  refine ⟨φ, ?_, ?_, ?_⟩
  · rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
    have hval := congrArg Units.val h
    change Matrix.fromBlocks A₁.val 0 0 B₁.val = Matrix.fromBlocks A₂.val 0 0 B₂.val at hval
    have hA : A₁ = A₂ := by
      apply Units.ext
      ext i j
      have := congrFun (congrFun hval (Sum.inl i)) (Sum.inl j)
      simpa using this
    have hB : B₁ = B₂ := by
      apply Units.ext
      ext i j
      have := congrFun (congrFun hval (Sum.inr i)) (Sum.inr j)
      simpa using this
    rw [hA, hB]
  · intro A B; rfl
  · intro A B
    change (Matrix.fromBlocks A.val 0 0 B.val).det = A.val.det * B.val.det
    exact Matrix.det_fromBlocks_zero₂₁ A.val 0 B.val
