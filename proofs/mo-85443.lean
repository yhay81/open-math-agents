import OMAStatements.S_mo_85443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85443.main := by
  intro c
  constructor
  · intro h f
    have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have h12 : c 0 + c 3 = 0 := by
      have := h 1 2 (by decide)
      simpa [Fin.sum_univ_four] using this
    have h13 : c 0 + c 2 = 0 := by
      have := h 1 3 (by decide)
      simpa [Fin.sum_univ_four] using this
    have h23 : c 0 + c 1 = 0 := by
      have := h 2 3 (by decide)
      simpa [Fin.sum_univ_four] using this
    fin_cases f
    · rfl
    · exact (hz (c 0) (c 1) h23).symm
    · exact (hz (c 0) (c 2) h13).symm
    · exact (hz (c 0) (c 3) h12).symm
  · intro hc i j hij
    have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four]
    all_goals exact hz2 (c 0)
