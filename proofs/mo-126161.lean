import OMAStatements.S_mo_126161
import Mathlib

open OMA.S_mo_126161 in
theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    simp
  · rintro ⟨x, y⟩ hmem
    simp only [Finset.mem_product, Finset.mem_Icc] at hmem
    rcases hmem with ⟨⟨hx1, hxm⟩, ⟨hy1, hyn⟩⟩
    refine ⟨by omega, by omega, ?_⟩
    nlinarith
