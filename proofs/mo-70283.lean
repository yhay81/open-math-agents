import OMAStatements.S_mo_70283
import Mathlib

open OMA.S_mo_70283

private lemma Dquot {K : Type} [Field K] (D : Derivation ℤ K K) (a b : K) (hb : b ≠ 0) :
    D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  have h : D (a / b * b) = D a := by rw [div_mul_cancel₀ a hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have e : a / b * b = a := div_mul_cancel₀ a hb
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  linear_combination b * h - D b * e

theorem OMA.solution : type_of% @OMA.S_mo_70283.main := by
  intro K _ D t f ht hf hDt
  have hG1 : G1 D t ≠ 0 := div_ne_zero hDt ht
  simp only [Dt, p1, p2, G2]
  rw [Dquot D _ _ hG1, Dquot D _ _ hf]
  field_simp
  ring
