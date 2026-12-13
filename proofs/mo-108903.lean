import OMAStatements.S_mo_108903
import Mathlib.Tactic.Linarith

open OMA.S_mo_108903

theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  intro L _ hφ d hd hα
  rcases hφ with ⟨φ⟩
  rcases hα with ⟨α, hα⟩
  have hmap : (φ α) ^ 2 = -(d : ℝ) := by
    have h1 := congrArg φ hα
    rw [map_pow, map_neg, map_ratCast] at h1
    exact h1
  have hsq : 0 ≤ (φ α) ^ 2 := sq_nonneg (φ α)
  have hdR : (0 : ℝ) < (d : ℝ) := Rat.cast_pos.2 hd
  linarith
