import OMAStatements.S_mo_277044
import Mathlib

open OMA.S_mo_277044

theorem OMA.solution : type_of% @OMA.S_mo_277044.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    exact ⟨rfl, by simp [cy3Mirror, cy3Chi]; ring⟩
  · rintro ⟨a, b⟩ hK hrig
    simp only [IsCY3Hodge, cy3Mirror, cy3Chi, cy3B3] at hK hrig ⊢
    omega
  · rintro ⟨a, b⟩
    refine ⟨by simp [IsCY3Hodge, cy3Mirror], fun heq => ?_⟩
    have hab : b = a := congrArg Prod.fst heq
    simp [cy3Chi, hab]
  · refine ⟨by norm_num [cy3Chi], by norm_num [cy3Chi], by norm_num [cy3Chi], rfl⟩
  · rintro ⟨a, b⟩
    simp only [cy3Chi, cy3B3]
    refine ⟨⟨(a : ℤ) - (b : ℤ), rfl⟩, ⟨1 + b, by omega⟩, by omega, by omega⟩
