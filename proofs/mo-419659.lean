import OMAStatements.S_mo_419659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419659.main := by
  constructor
  · intro f hmono ⟨C, hC⟩
    have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
    have hbdd : BddAbove (Set.range f) := ⟨C, by rintro _ ⟨d, rfl⟩; exact hC d⟩
    let M : ℕ := sSup (Set.range f)
    have hmem : M ∈ Set.range f := Nat.sSup_mem hne hbdd
    obtain ⟨N, hN⟩ := hmem
    refine ⟨N, fun d hd ↦ le_antisymm ?_ (hmono hd)⟩
    rw [hN]
    exact le_csSup hbdd ⟨d, rfl⟩
  · intro r
    constructor
    · rintro ⟨C, hC⟩
      exact ⟨C, fun d ↦ by have := hC d; omega⟩
    · rintro ⟨C, hC⟩
      exact ⟨C, fun d ↦ by have := hC d; omega⟩
