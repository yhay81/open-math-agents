import OMAStatements.S_mo_101303
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open OMA.S_mo_101303

namespace OMA.P_mo_101303

theorem completionOp_norm {p : ℕ} [Fact p.Prime] (R : UnitarySmoothIrrep p)
    (g : GL2Padic p) (x : UniformSpace.Completion R.V) :
    ‖completionOp R g x‖ = ‖x‖ := by
  let f : R.V →ₗᵢ[ℂ] R.V := ⟨R.ρ g, R.isUnitary g⟩
  have hf : UniformContinuous f := f.isometry.uniformContinuous
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (continuous_norm.comp (completionOp R g).continuous) continuous_norm
  · intro a
    change ‖UniformSpace.Completion.map f a‖ = ‖(a : UniformSpace.Completion R.V)‖
    rw [UniformSpace.Completion.map_coe hf, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact R.isUnitary g a

/-- The 1-dimensional non-unitary character g ↦ |det g|_2 acting on ℂ. -/
noncomputable def detNormRep : HilbertIrrep 2 where
  H := ℂ
  π :=
    { toFun := fun g =>
        (‖(Matrix.GeneralLinearGroup.det g : ℚ_[2])‖ : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        ext
        simp
      map_mul' := fun g₁ g₂ => by
        ext
        simp [map_mul, norm_mul, mul_comm] }
  isStronglyContinuous := fun z => by
    have hdet : Continuous (fun g : GL2Padic 2 => (Matrix.GeneralLinearGroup.det g : ℚ_[2])) := by
      have hval : Continuous (fun g : GL2Padic 2 => (g : Matrix (Fin 2) (Fin 2) ℚ_[2])) :=
        Units.continuous_val
      have hm : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℚ_[2] => M.det) :=
        Continuous.matrix_det continuous_id
      exact hm.comp hval
    have hnorm : Continuous (fun g : GL2Padic 2 =>
        (‖(Matrix.GeneralLinearGroup.det g : ℚ_[2])‖ : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.comp hdet)
    change Continuous (fun g : GL2Padic 2 =>
      (‖(Matrix.GeneralLinearGroup.det g : ℚ_[2])‖ : ℂ) * z)
    exact hnorm.mul continuous_const
  isHilbertIrred := fun W _ _ => by
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      rw [Submodule.eq_top_iff']
      intro z
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hz : z = (z * w⁻¹) • w := by
        simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0]
      rw [hz]
      exact W.smul_mem _ hw

/-- The diagonal matrix diag(2⁻ⁿ, 1) in GL_2(ℚ_2). -/
noncomputable def diagPow (n : ℕ) : GL2Padic 2 where
  val := Matrix.diagonal ![(2 : ℚ_[2])⁻¹ ^ n, 1]
  inv := Matrix.diagonal ![(2 : ℚ_[2]) ^ n, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal, inv_pow]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal, inv_pow]

theorem det_diagPow (n : ℕ) :
    (Matrix.GeneralLinearGroup.det (diagPow n) : ℚ_[2]) = (2 : ℚ_[2])⁻¹ ^ n := by
  change Matrix.det (Matrix.diagonal ![(2 : ℚ_[2])⁻¹ ^ n, 1]) = (2 : ℚ_[2])⁻¹ ^ n
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp

theorem norm_det_diagPow (n : ℕ) :
    ‖(Matrix.GeneralLinearGroup.det (diagPow n) : ℚ_[2])‖ = (2 : ℝ) ^ n := by
  rw [det_diagPow, norm_pow, norm_inv]
  have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  rw [h2, inv_inv]

end OMA.P_mo_101303

open OMA.P_mo_101303 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101303.main) := by
  intro h
  obtain ⟨_, _, hsurj⟩ := h 2
  obtain ⟨R, T, hT⟩ := hsurj detNormRep
  let oneH : detNormRep.H := (1 : ℂ)
  let x₀ : UniformSpace.Completion R.V := T.symm oneH
  have hbound : ∀ g : GL2Padic 2,
      ‖(Matrix.GeneralLinearGroup.det g : ℚ_[2])‖ ≤ ‖T.toContinuousLinearMap‖ * ‖x₀‖ := by
    intro g
    have h1 : ‖detNormRep.π g oneH‖ = ‖(Matrix.GeneralLinearGroup.det g : ℚ_[2])‖ := by
      change ‖(‖(Matrix.GeneralLinearGroup.det g : ℚ_[2])‖ : ℂ) * (1 : ℂ)‖ = _
      simp
    rw [← h1, ← T.apply_symm_apply oneH, ← hT g x₀]
    calc
      ‖T (completionOp R g x₀)‖
          ≤ ‖T.toContinuousLinearMap‖ * ‖completionOp R g x₀‖ :=
        T.toContinuousLinearMap.le_opNorm _
      _ = ‖T.toContinuousLinearMap‖ * ‖x₀‖ := by
        rw [completionOp_norm]
  obtain ⟨n, hn⟩ := exists_nat_gt (‖T.toContinuousLinearMap‖ * ‖x₀‖)
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self
  have hle := hbound (diagPow n)
  rw [norm_det_diagPow] at hle
  linarith
