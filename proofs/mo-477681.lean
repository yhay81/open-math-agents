import OMAStatements.S_mo_477681

theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  intro F _ n
  have hne : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ‖g.val.det‖ ≠ 0 := fun g =>
    norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det g).isUnit.ne_zero
  let φ : Matrix.GeneralLinearGroup (Fin n) F →* ℝˣ := {
    toFun := fun g => Units.mk0 ‖g.val.det‖ (hne g)
    map_one' := by
      ext
      simp
    map_mul' := fun g h => by
      ext
      change ‖(g * h).val.det‖ = ‖g.val.det‖ * ‖h.val.det‖
      rw [Units.val_mul, Matrix.det_mul, norm_mul]
  }
  refine ⟨φ.ker, MonoidHom.normal_ker φ, fun g => ?_⟩
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl
