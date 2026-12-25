import OMAStatements.S_mo_92112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst heq
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have hsub : s * (x - y) = 0 := by rw [mul_sub, heq, sub_self]
  rcases mul_eq_zero.mp hsub with hs | hxy0
  · exact ⟨hs, hs⟩
  · exact absurd (sub_eq_zero.mp hxy0) hxy
