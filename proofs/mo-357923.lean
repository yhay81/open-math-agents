import OMAStatements.S_mo_357923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357923.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro g k
    unfold OMA.S_mo_357923.rho
    omega
  · intro g k d
    unfold OMA.S_mo_357923.rho
    omega
  · intro δ m hδ hm
    unfold OMA.S_mo_357923.surfaceCurveGenus
    have hδq : (5 : ℚ) ≤ (δ : ℚ) := by exact_mod_cast hδ
    have hmq : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    constructor
    · ring
    · have h1 : (5 : ℚ) ≤ (δ : ℚ) * (m : ℚ) := by nlinarith
      have h2 : (2 : ℚ) ≤ (δ : ℚ) + (m : ℚ) - 4 := by linarith
      nlinarith
