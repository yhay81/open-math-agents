import OMAStatements.S_mo_501090

open OMA.S_mo_501090

theorem OMA.solution : type_of% @OMA.S_mo_501090.main := by
  have hneg_ne_one : (-1 : Circle) ≠ 1 := by
    intro h
    have h1 : (-1 : ℂ) = 1 := congrArg Subtype.val h
    norm_num at h1
  let ι : C(Sphere2, Complement) :=
    { toFun := fun x => ⟨((-1, 1), x), by
        change ((-1 : Circle), (1 : Circle)) ≠ (1, 1)
        intro h
        exact hneg_ne_one (congrArg Prod.fst h)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_const.prodMk continuous_id }
  let r : C(Complement, Sphere2) :=
    { toFun := fun p => p.1.2
      continuous_toFun := continuous_snd.comp continuous_subtype_val }
  have hri : r.comp ι = ContinuousMap.id Sphere2 := by
    ext x
    rfl
  refine ⟨ι, r, hri, ?_, ?_, ?_⟩
  · -- Homotopy from `((-1, 1), x)` to `((1, 1), x)` in `T² × S²` via `t ↦ Circle.exp (π * (1 - t))`
    refine ⟨{
      toFun := fun p => ((Circle.exp (Real.pi * (1 - (p.1 : ℝ))), 1), p.2)
      continuous_toFun := by
        have h1 : Continuous (fun p : unitInterval × Sphere2 =>
            Circle.exp (Real.pi * (1 - (p.1 : ℝ)))) :=
          Circle.exp.continuous.comp
            (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
        exact (h1.prodMk continuous_const).prodMk continuous_snd
      map_zero_left := fun x => by
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext
            change Complex.exp (((Real.pi * (1 - (0 : ℝ)) : ℝ) : ℂ) * Complex.I) = -1
            simp [Complex.exp_pi_mul_I]
          · rfl
        · rfl
      map_one_left := fun x => by
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext
            change Complex.exp (((Real.pi * (1 - (1 : ℝ)) : ℝ) : ℂ) * Complex.I) = 1
            simp
          · rfl
        · rfl }⟩
  · intro Y _ g₁ g₂ ⟨H⟩
    refine ⟨{
      toFun := fun p => r (H p)
      continuous_toFun := r.continuous.comp H.continuous
      map_zero_left := fun y => by
        simp [r, ι]
      map_one_left := fun y => by
        simp [r, ι] }⟩
  · intro x₀ ⟨H⟩
    refine ⟨{
      toFun := fun p => r (H p)
      continuous_toFun := r.continuous.comp H.continuous
      map_zero_left := fun x => by
        simp [r, ι]
      map_one_left := fun x => by
        simp [r, ι] }⟩
