import OMAStatements.S_mo_301181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301181.main := by
  refine ⟨?_, fun vΔ vω k ↦ ⟨by ring, ⟨-k, by ring⟩⟩⟩
  intro K _ u ω c4 c6 Δ hu hω
  dsimp only
  have hui : u⁻¹ ≠ 0 := inv_ne_zero hu
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · field_simp [hui, hω]
  · field_simp [hui, hω]
  · field_simp [hui, hω]
  · intro hΔ; field_simp [hui, hΔ]
