import OMAStatements.S_mo_449261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449261.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M
    refine ⟨Int.isUnit_iff, (Matrix.isUnit_iff_isUnit_det M).symm, ?_⟩
    intro hu
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hu
    constructor
    · intro x y hxy
      have h1 : (U⁻¹.1 * M).mulVec x = (U⁻¹.1 * M).mulVec y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      rw [← hU, Units.inv_mul, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    · intro y
      refine ⟨U⁻¹.1.mulVec y, ?_⟩
      rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
  · rw [Matrix.det_fin_two]; simp [OMA.S_mo_449261.coneA1]
  · intro hu
    have hdet : OMA.S_mo_449261.coneA1.det = 2 := by
      rw [Matrix.det_fin_two]; simp [OMA.S_mo_449261.coneA1]
    rw [hdet, Int.isUnit_iff] at hu
    omega
  · rw [Matrix.det_fin_two]; simp [OMA.S_mo_449261.coneA1Left]
  · rw [show OMA.S_mo_449261.coneA1Left.det = 1 by rw [Matrix.det_fin_two]; simp [OMA.S_mo_449261.coneA1Left]]
    exact isUnit_one
  · rw [Matrix.det_fin_two]; simp [OMA.S_mo_449261.coneA1Right]
  · rw [show OMA.S_mo_449261.coneA1Right.det = 1 by rw [Matrix.det_fin_two]; simp [OMA.S_mo_449261.coneA1Right]]
    exact isUnit_one
  · omega
