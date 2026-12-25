import OMAStatements.S_mo_220040
import Mathlib

open OMA.S_mo_220040 in
theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hsurj
  have hle : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hle
  simp at hle
