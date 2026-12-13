import OMAStatements.S_mo_359608

theorem OMA.solution : type_of% @OMA.S_mo_359608.main := by
  intro k V _ _ _
  refine ⟨fun v => ExteriorAlgebra.ι_sq_zero v, ?_, ?_⟩
  · intro v w
    have h := ExteriorAlgebra.ι_sq_zero (R := k) (v + w)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro n v σ
    have h := (ExteriorAlgebra.ιMulti k n).map_perm v σ
    simp only [ExteriorAlgebra.ιMulti_apply, Function.comp_def] at h
    simpa [Units.smul_def] using h
