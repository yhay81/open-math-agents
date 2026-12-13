import OMAStatements.S_mo_460455

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  constructor
  · intro A _ _ u a
    ext c
    simp only [spectrum.mem_iff, not_iff_not]
    have hconj : algebraMap ℂ A c - (u : A) * a * ((u⁻¹ : Aˣ) : A) =
        (u : A) * (algebraMap ℂ A c - a) * ((u⁻¹ : Aˣ) : A) := by
      rw [mul_sub, sub_mul, mul_assoc, ← Algebra.commutes c (u : A)]
      simp [mul_assoc]
    rw [hconj]
    constructor
    · intro h
      have h1 : IsUnit (((u⁻¹ : Aˣ) : A) * ((u : A) * (algebraMap ℂ A c - a) * ((u⁻¹ : Aˣ) : A)) * (u : A)) :=
        (u⁻¹.isUnit.mul h).mul u.isUnit
      simpa [mul_assoc] using h1
    · intro h
      exact (u.isUnit.mul h).mul u⁻¹.isUnit
  · intro H _ _ u J
    refine ⟨{
      toFun := fun x => u (J (u (J x)))
      invFun := fun x => J.symm (u.symm (J.symm (u.symm x)))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp [map_smulₛₗ]
      norm_map' := fun x => by simp
    }, fun _ => rfl⟩
