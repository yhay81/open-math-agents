import OMAStatements.S_mo_172837
import Mathlib

open OMA.S_mo_172837 in
theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  change perturbedPath a b d₁ d₂ d₃ 1 1 * perturbedPath a b d₁ d₂ d₃ 2 2 -
    perturbedPath a b d₁ d₂ d₃ 1 2 * perturbedPath a b d₁ d₂ d₃ 2 1 = _
  have h11 : perturbedPath a b d₁ d₂ d₃ 1 1 = a + b + d₂ := rfl
  have h12 : perturbedPath a b d₁ d₂ d₃ 1 2 = -b := rfl
  have h21 : perturbedPath a b d₁ d₂ d₃ 2 1 = -b := rfl
  have h22 : perturbedPath a b d₁ d₂ d₃ 2 2 = b + d₃ := rfl
  rw [h11, h12, h21, h22]
  ring
