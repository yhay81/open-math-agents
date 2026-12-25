import OMAStatements.S_mo_474312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474312.main := by
  constructor
  · intro R H₁ H₂ H₃ _ _ _ _ _ _ _ a b c
    constructor
    · constructor
      · intro h; ext x
        have hx : c (b (a x)) = x := congrArg (fun e : H₁ ≃ₗ[R] H₁ ↦ e x) h
        exact c.symm_apply_eq.mpr hx.symm |>.symm
      · intro h; ext x
        have hx : b (a x) = c.symm x := congrArg (fun e : H₁ ≃ₗ[R] H₃ ↦ e x) h
        change c (b (a x)) = x
        rw [hx, c.apply_symm_apply]
    · constructor
      · intro h; ext y
        have hy : c (b (a (a.symm y))) = a.symm y := congrArg (fun e : H₁ ≃ₗ[R] H₁ ↦ e (a.symm y)) h
        simpa using hy
      · intro h; ext x
        have hx : c (b (a x)) = a.symm (a x) := congrArg (fun e : H₂ ≃ₗ[R] H₁ ↦ e (a x)) h
        simpa using hx
  · intro R _ n a b c
    refine ⟨?_, ?_, ?_⟩
    · change (c.val * b.val * a.val).det = _
      rw [Matrix.det_mul, Matrix.det_mul]
    · intro h1
      have := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) R ↦ u.val.det) h1
      change (c.val * b.val * a.val).det = (1 : Matrix (Fin n) (Fin n) R).det at this
      rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at this
    · change (c.val * b.val * a.val).trace = (a.val * c.val * b.val).trace
      rw [Matrix.trace_mul_comm (c.val * b.val) a.val, Matrix.mul_assoc]
