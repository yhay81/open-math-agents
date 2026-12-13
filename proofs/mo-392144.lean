import OMAStatements.S_mo_392144
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_392144 UpperHalfPlane

theorem OMA.solution : type_of% @OMA.S_mo_392144.main := by
  intro z w
  have hz : 0 < z.im := z.im_pos
  have hw : 0 < w.im := w.im_pos
  have hcosh : Real.cosh (dist z w) = 1 + ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (2 * z.im * w.im) := by
    simpa [dist_eq_norm] using UpperHalfPlane.cosh_dist z w
  constructor
  · rw [hcosh]
    field_simp [hz.ne', hw.ne']
    ring
  · have hwinv : (matOfUpper w)⁻¹ = !![w.im⁻¹, -(w.re / w.im); 0, 1] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matOfUpper, Matrix.mul_apply, Fin.sum_univ_two, hw.ne']
      field_simp [hw.ne']
      ring
    have hprod : (matOfUpper w)⁻¹ * matOfUpper z = !![z.im / w.im, (z.re - w.re) / w.im; 0, 1] := by
      rw [hwinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matOfUpper, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hprod, hcosh]
    have hdet : (!![z.im / w.im, (z.re - w.re) / w.im; (0 : ℝ), 1]).det = z.im / w.im := by
      simp [Matrix.det_fin_two]
    have hfrob : frobNormSq !![z.im / w.im, (z.re - w.re) / w.im; (0 : ℝ), 1] =
        (z.im / w.im) ^ 2 + ((z.re - w.re) / w.im) ^ 2 + 1 := by
      simp [frobNormSq, Fin.sum_univ_two]
    have hnorm : ‖(z : ℂ) - (w : ℂ)‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hdet, hfrob, hnorm]
    field_simp [hz.ne', hw.ne']
    ring
