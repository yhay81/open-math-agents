import OMAStatements.S_mo_320464
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
  have hdx : (X - C x : Polynomial ℤ) ∣ p := Polynomial.dvd_iff_isRoot.mpr hx.2
  rcases hdx with ⟨q, hq⟩
  have hnotu : ¬ IsUnit (X - C x : Polynomial ℤ) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  have hqu : IsUnit q := (hp.isUnit_or_isUnit hq).resolve_left hnotu
  have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
  have hqC := Polynomial.eq_C_of_natDegree_eq_zero hdegq
  have hq0 : q.coeff 0 ≠ 0 := fun hz => hqu.ne_zero (by rw [hqC, hz, map_zero])
  have hev : (y - x) * q.coeff 0 = 0 := by
    have := congrArg (Polynomial.eval y) hq
    rw [hy.2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hqC, Polynomial.eval_C] at this
    exact this.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right hq0) |>.symm
