import OMAStatements.S_mo_31920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have hcos_d : ∀ u : ℝ, deriv (fun s => r * Real.cos s) u = -r * Real.sin u := fun u => by
    have := (Real.hasDerivAt_cos u).const_mul r
    simpa [mul_comm, neg_mul] using this.deriv
  have hsin_d : ∀ u : ℝ, deriv (fun s => r * Real.sin s) u = r * Real.cos u := fun u => by
    have := (Real.hasDerivAt_sin u).const_mul r
    simpa using this.deriv
  have hconst_d : ∀ u : ℝ, deriv (fun _ : ℝ => h) u = 0 := fun u =>
    (hasDerivAt_const u h).deriv
  have hcos_d2 : deriv (fun s => -r * Real.sin s) t = -r * Real.cos t := by
    have := (Real.hasDerivAt_sin t).const_mul (-r)
    simpa using this.deriv
  have hsin_d2 : deriv (fun s => r * Real.cos s) t = -r * Real.sin t := hcos_d t
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_31920.sqNorm, OMA.S_mo_31920.latitude]
    nlinarith [htrig, hh]
  · ext i; fin_cases i <;>
      simp [OMA.S_mo_31920.latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp [OMA.S_mo_31920.sqNorm, OMA.S_mo_31920.latitude, hcos_d, hsin_d, hconst_d]
    nlinarith [htrig]
  · have hta0 : OMA.S_mo_31920.tangentAcceleration r h t 0 = -r * Real.cos t + r ^ 3 * Real.cos t := by
      simp only [OMA.S_mo_31920.tangentAcceleration, OMA.S_mo_31920.latitude,
        Matrix.cons_val_zero]
      have hd1 : (fun s => deriv (fun u => r * Real.cos u) s) = fun s => -r * Real.sin s :=
        funext hcos_d
      rw [hd1, hcos_d2]; ring
    have hta1 : OMA.S_mo_31920.tangentAcceleration r h t 1 = -r * Real.sin t + r ^ 3 * Real.sin t := by
      simp only [OMA.S_mo_31920.tangentAcceleration, OMA.S_mo_31920.latitude,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hd1 : (fun s => deriv (fun u => r * Real.sin u) s) = fun s => r * Real.cos s :=
        funext hsin_d
      rw [hd1, hsin_d2]; ring
    have hta2 : OMA.S_mo_31920.tangentAcceleration r h t 2 = r ^ 2 * h := by
      simp only [OMA.S_mo_31920.tangentAcceleration, OMA.S_mo_31920.latitude]
      change deriv (fun s => deriv (fun _ : ℝ => h) s) t + r ^ 2 * h = r ^ 2 * h
      have hd1 : (fun s => deriv (fun _ : ℝ => h) s) = fun _ => 0 := funext hconst_d
      rw [hd1, (hasDerivAt_const t (0 : ℝ)).deriv, zero_add]
    rw [OMA.S_mo_31920.sqNorm, hta0, hta1, hta2]
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hnum : (-r * Real.cos t + r ^ 3 * Real.cos t) ^ 2 +
        (-r * Real.sin t + r ^ 3 * Real.sin t) ^ 2 + (r ^ 2 * h) ^ 2 = r ^ 2 * h ^ 2 := by
      have hr2 : r ^ 2 - 1 = -h ^ 2 := by linarith
      calc (-r * Real.cos t + r ^ 3 * Real.cos t) ^ 2 +
            (-r * Real.sin t + r ^ 3 * Real.sin t) ^ 2 + (r ^ 2 * h) ^ 2
          = r ^ 2 * (r ^ 2 - 1) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) + r ^ 4 * h ^ 2 := by ring
        _ = r ^ 2 * (-h ^ 2) ^ 2 * 1 + r ^ 4 * h ^ 2 := by rw [hr2, htrig]
        _ = r ^ 2 * h ^ 2 * (h ^ 2 + r ^ 2) := by ring
        _ = r ^ 2 * h ^ 2 := by rw [show h ^ 2 + r ^ 2 = 1 by linarith, mul_one]
    rw [hnum]
    field_simp [hr_ne]
