import OMAStatements.S_mo_238373
import Mathlib

open OMA.S_mo_238373

theorem OMA.solution : type_of% @OMA.S_mo_238373.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ c₁
    rw [two_nsmul]
    constructor
    · exact eq_neg_of_add_eq_zero_left
    · intro h
      calc c₁ + c₁ = -c₁ + c₁ := by rw [← h]
        _ = 0 := neg_add_cancel c₁
  · intro A _ _ c
    calc (2 : ℕ) • c = c + c := two_nsmul c
      _ = (1 : ZMod 2) • c + (1 : ZMod 2) • c := by rw [one_smul]
      _ = ((1 : ZMod 2) + (1 : ZMod 2)) • c := (add_smul _ _ _).symm
      _ = (0 : ZMod 2) • c := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
      _ = 0 := zero_smul _ _
  · intro G _ S _ hne μ α hshift
    obtain ⟨x₀⟩ := hne
    constructor
    · intro hinv g
      have h := (hshift g x₀).symm.trans (hinv g x₀)
      have hR : ((Multiplicative.toAdd (μ g) : ℤ) : ℝ) = 0 := by linarith
      have hZ : Multiplicative.toAdd (μ g) = 0 := by exact_mod_cast hR
      calc μ g = Multiplicative.ofAdd (Multiplicative.toAdd (μ g)) := rfl
        _ = Multiplicative.ofAdd 0 := by rw [hZ]
        _ = 1 := ofAdd_zero
    · intro h1 g x
      rw [hshift, h1 g, toAdd_one, Int.cast_zero, add_zero]
  · intro G _ S _ m μ α hshift hdvd g x
    rw [hshift, Int.floor_add_intCast]
    obtain ⟨k, hk⟩ := hdvd g
    rw [hk]
    push_cast
    simp
  · intro G _ S _ μ α₁ α₂ h1 h2 g x
    rw [h1, h2]
    ring
