import OMAStatements.S_mo_406096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  open OMA.S_mo_406096 in
  constructor
  · intro m n hmn
    unfold bound
    have hcoeff : 0 ≤ 2 * p / (p + 1) := by positivity
    have hbase : 1 ≤ abundance p k * (p / (p + 1)) := by
      have hge2 : 1 + p⁻¹ ≤ abundance p k := by
        unfold abundance
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (p⁻¹) ^ j) hsub
          (fun j _ _ => by positivity)
        simpa [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide)] using this
      have hp1 : 0 < p + 1 := by linarith
      have hmul : (1 + p⁻¹) * (p / (p + 1)) = 1 := by
        field_simp [hp.ne', hp1.ne']
      have hfac : 0 ≤ p / (p + 1) := by positivity
      calc (1 : ℝ) = (1 + p⁻¹) * (p / (p + 1)) := hmul.symm
        _ ≤ abundance p k * (p / (p + 1)) := mul_le_mul_of_nonneg_right hge2 hfac
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hmn) hcoeff
  · unfold bound; simp
