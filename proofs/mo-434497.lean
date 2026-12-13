import OMAStatements.S_mo_434497
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Bilinear

open MeasureTheory Set intervalIntegral InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_434497.main := by
  intro V _ _ _ R M α Bz hR hM hα hint hbdd hcoer f
  have hle : -R ≤ R := by linarith
  -- Construct the averaged continuous bilinear form B(u, v) = ∫_{-R}^R Bz z u v dz
  let Blin : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∫ z in (-R)..R, Bz z u v
          map_add' := fun v₁ v₂ => by
            simp only [map_add]
            exact intervalIntegral.integral_add (hint u v₁) (hint u v₂)
          map_smul' := fun c v => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            exact intervalIntegral.integral_const_mul c _ }
      map_add' := fun u₁ u₂ => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          ContinuousLinearMap.add_apply]
        exact intervalIntegral.integral_add (hint u₁ v) (hint u₂ v)
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, map_smul, ContinuousLinearMap.smul_apply]
        exact intervalIntegral.integral_const_mul c _ }
  have hB_bound : ∀ u v : V, ‖Blin u v‖ ≤ (2 * R * M) * ‖u‖ * ‖v‖ := by
    intro u v
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (f := fun z => Bz z u v) (C := M * ‖u‖ * ‖v‖)
      (fun z hz => by
        rw [uIoc_of_le hle] at hz
        simpa [Real.norm_eq_abs] using hbdd z ⟨le_of_lt hz.1, hz.2⟩ u v)
    have hlen : |R - (-R)| = 2 * R := by
      have : R - (-R) = 2 * R := by ring
      rw [this, abs_of_pos (by linarith)]
    rw [hlen] at hnorm
    calc ‖Blin u v‖ = ‖∫ z in (-R)..R, Bz z u v‖ := rfl
      _ ≤ M * ‖u‖ * ‖v‖ * (2 * R) := hnorm
      _ = 2 * R * M * ‖u‖ * ‖v‖ := by ring
  let B : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.mkContinuous₂ Blin (2 * R * M) hB_bound
  have hB_apply : ∀ u v : V, B u v = ∫ z in (-R)..R, Bz z u v := fun _ _ => rfl
  have hB_coer : IsCoercive B := by
    refine ⟨2 * R * α, by positivity, fun u => ?_⟩
    rw [hB_apply]
    have hconst : (2 * R * α) * ‖u‖ * ‖u‖ = ∫ _ in (-R)..R, (α * ‖u‖ * ‖u‖) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst]
    exact intervalIntegral.integral_mono_on hle
      (continuous_const.intervalIntegrable (-R) R) (hint u u)
      (fun z hz => hcoer z hz u)
  -- Apply Lax-Milgram + Riesz representation
  let e : V ≃L[ℝ] V := hB_coer.continuousLinearEquivOfBilin
  let y : V := (toDual ℝ V).symm f
  refine ⟨e.symm y, ?_, ?_⟩
  · intro v
    rw [← hB_apply, ← hB_coer.continuousLinearEquivOfBilin_apply (e.symm y) v]
    change inner ℝ (e (e.symm y)) v = f v
    rw [e.apply_symm_apply]
    exact congrArg (fun g : V →L[ℝ] ℝ => g v) ((toDual ℝ V).apply_symm_apply f)
  · intro u hu
    have heu : e u = y := by
      apply (toDual ℝ V).injective
      ext v
      have h1 : (toDual ℝ V) (e u) v = B u v :=
        hB_coer.continuousLinearEquivOfBilin_apply u v
      have h2 : (toDual ℝ V) y v = f v :=
        congrArg (fun g : V →L[ℝ] ℝ => g v) ((toDual ℝ V).apply_symm_apply f)
      rw [h1, h2, hB_apply, hu v]
    have := congrArg e.symm heu
    simpa using this
