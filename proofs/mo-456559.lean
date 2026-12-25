import OMAStatements.S_mo_456559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456559.main := by
  intro G X _ _ H hN R hR
  constructor
  · intro x hx g h hh
    have hconj : g⁻¹ * h * g ∈ H := by
      have := hN.conj_mem h hh g⁻¹
      simpa [mul_assoc] using this
    calc h • (g • x) = (h * g) • x := (mul_smul h g x).symm
      _ = (g * (g⁻¹ * h * g)) • x := by group
      _ = g • ((g⁻¹ * h * g) • x) := mul_smul g _ x
      _ = g • x := by rw [hx _ hconj]
  · intro x
    constructor
    · intro h
      exact ⟨fun k _ => h k, fun r _ => h r⟩
    · rintro ⟨hx, hrx⟩ g
      rcases hR g with ⟨r, hr, h, hh, rfl⟩
      rw [mul_smul, hx h hh, hrx r hr]
