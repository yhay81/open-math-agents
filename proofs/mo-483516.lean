import OMAStatements.S_mo_483516
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic

open OMA.S_mo_483516 MvPolynomial

private lemma pderiv_comm_fin2 (i j : Fin 2) (f : MvPolynomial (Fin 2) ℂ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    have hadd : m + Finsupp.single j 1 + Finsupp.single i 1 =
        m + Finsupp.single i 1 + Finsupp.single j 1 := by
      rw [add_assoc, add_comm (Finsupp.single j 1), ← add_assoc]
    rw [hadd]
    simp only [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hji, add_zero]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_483516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    unfold poissonBracket
    ring
  · intro f g h
    unfold poissonBracket
    simp only [pderiv_mul]
    ring
  · intro f g h
    unfold poissonBracket
    simp only [map_sub, pderiv_mul]
    rw [pderiv_comm_fin2 1 0 f, pderiv_comm_fin2 1 0 g, pderiv_comm_fin2 1 0 h]
    ring
  · intro f g
    unfold lieBracket hamField poissonBracket
    ext
    · simp only [map_sub, pderiv_mul]
      rw [pderiv_comm_fin2 1 0 f, pderiv_comm_fin2 1 0 g]
      ring
    · simp only [map_sub, map_neg, pderiv_mul]
      rw [pderiv_comm_fin2 1 0 f, pderiv_comm_fin2 1 0 g]
      ring
  · intro f
    unfold holoDiv hamField
    simp only [map_neg]
    rw [pderiv_comm_fin2 1 0 f]
    ring
  · refine ⟨(X (0 : Fin 2), 0), ?_, ?_⟩
    · unfold holoDiv
      simp [pderiv_X_self]
    · intro f hEq
      have hdiv : holoDiv (hamField f) = holoDiv (X (0 : Fin 2), 0) := congrArg holoDiv hEq
      have h0 : holoDiv (hamField f) = 0 := by
        unfold holoDiv hamField
        simp only [map_neg]
        rw [pderiv_comm_fin2 1 0 f]
        ring
      have h1 : holoDiv (X (0 : Fin 2), 0) = 1 := by
        unfold holoDiv
        simp [pderiv_X_self]
      rw [h0, h1] at hdiv
      exact zero_ne_one hdiv
