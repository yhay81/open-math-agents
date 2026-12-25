import OMAStatements.S_mo_267261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have h1 : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) := by
    have hr_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hr_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hg := hasSum_geometric_of_lt_one hr_nn hr_lt
    convert hg using 1
    · ext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    · rw [one_div]
  have hne1 : 1 - Real.exp (-t) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have h2 : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    have he1 : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
      have : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    field_simp [hne1, hne2]
    linarith [he1]
  have h3 : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by
    rw [h2, Real.sinh_eq]
    ring
  exact ⟨h1, h2, h3⟩
