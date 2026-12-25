import OMAStatements.S_mo_331851
import Mathlib

open OMA.S_mo_331851 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_331851.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hpoly : (X - 1) * projClass n = X ^ (n + 1) - 1 := by
      unfold projClass
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    refine ⟨hpoly, ?_, ?_⟩
    · unfold projClass
      rw [Polynomial.eval_finset_sum]
      simp
    · intro q
      have h := congrArg (Polynomial.eval q) hpoly
      simpa using h
  · have h1 : projClass 1 = 1 + X := by
      unfold projClass; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    have h2 : projClass 2 = 1 + X + X ^ 2 := by
      unfold projClass
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp
    refine ⟨by rw [h1, h2]; ring, by rw [h1]; norm_num, fun q => by rw [h1]; simp; ring⟩
  · intro α β _ S Z T hsub
    exact ⟨Finset.card_sdiff_add_card_eq_card hsub, Finset.card_product S T⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    rintro ⟨e⟩
    have hcomm : ∀ x y : FreeGroup (Fin 2), x * y = y * x := fun x y => by
      have h := mul_comm (e.symm x) (e.symm y)
      have := congrArg e h
      simpa using this
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    have hab : a * b = b * a := hcomm a b
    have hred := congrArg FreeGroup.toWord hab
    have h1 : (a * b).toWord = [(0, true), (1, true)] := by
      dsimp only [a, b]
      change FreeGroup.toWord (FreeGroup.mk [(0, true)] * FreeGroup.mk [(1, true)]) = _
      rw [FreeGroup.mul_mk, FreeGroup.toWord_mk]
      decide
    have h2 : (b * a).toWord = [(1, true), (0, true)] := by
      dsimp only [a, b]
      change FreeGroup.toWord (FreeGroup.mk [(1, true)] * FreeGroup.mk [(0, true)]) = _
      rw [FreeGroup.mul_mk, FreeGroup.toWord_mk]
      decide
    rw [h1, h2] at hred
    simp at hred
