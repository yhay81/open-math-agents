import OMAStatements.S_mo_446144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  rcases hf with ⟨hf0, hfdef, hfadd, hfmul⟩
  rcases hg with ⟨hg0, hgdef, hgadd, hgmul⟩
  refine ⟨fun x => add_nonneg (hf0 x) (hg0 x), fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · constructor
    · intro h
      have hx : f x = 0 := by linarith [hf0 x, hg0 x]
      exact (hfdef x).mp hx
    · intro hx; dsimp only; rw [hx, (hfdef 0).mpr rfl, (hgdef 0).mpr rfl, add_zero]
  · linarith [hfadd x y, hgadd x y]
  · nlinarith [hf0 x, hf0 y, hg0 x, hg0 y, hfmul x y, hgmul x y]
