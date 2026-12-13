import OMAStatements.S_mo_461746
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_461746 Matrix

private lemma trace_conjTranspose_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.trace = 0) :
    Mᴴ.trace = 0 := by
  rw [Matrix.trace_conjTranspose, hM, star_zero]

theorem OMA.solution : type_of% @OMA.S_mo_461746.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    refine ⟨?_, ?_⟩
    · simp only [lieBracket, conjTranspose_sub, conjTranspose_mul, A.2.1, B.2.1,
        neg_mul, mul_neg, neg_neg, neg_sub]
    · simp only [lieBracket, Matrix.trace_sub, Matrix.trace_mul_comm A.1 B.1, sub_self]
  · refine ⟨?_, ?_⟩
    · rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
      have hv : A₁.1 + Complex.I • B₁.1 = A₂.1 + Complex.I • B₂.1 := congrArg Subtype.val h
      have hH := congrArg conjTranspose hv
      simp only [conjTranspose_add, conjTranspose_smul, A₁.2.1, B₁.2.1, A₂.2.1, B₂.2.1,
        Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg] at hH
      have hA : A₁.1 = A₂.1 := by
        ext i j
        have e1 := congrFun (congrFun hv i) j
        have e2 := congrFun (congrFun hH i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at e1 e2
        have h2 : (2 : ℂ) * A₁.1 i j = (2 : ℂ) * A₂.1 i j := by
          linear_combination e1 - e2
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      have hB : B₁.1 = B₂.1 := by
        ext i j
        have e1 := congrFun (congrFun hv i) j
        have e2 := congrFun (congrFun hH i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at e1 e2
        have h2 : (2 * Complex.I) * B₁.1 i j = (2 * Complex.I) * B₂.1 i j := by
          linear_combination e1 + e2
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) h2
      exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)
    · intro M
      let A : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (M.1 - M.1ᴴ)
      let B : Matrix (Fin n) (Fin n) ℂ := (-(Complex.I / 2)) • (M.1 + M.1ᴴ)
      have hAH : Aᴴ = -A := by
        ext i j
        simp only [A, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, Complex.star_def, map_div₀, map_one,
          map_ofNat, starRingEnd_self_apply]
        ring
      have hAtr : A.trace = 0 := by
        simp only [A, Matrix.trace_smul, Matrix.trace_sub, M.2, trace_conjTranspose_zero M.2,
          sub_self, smul_zero]
      have hBH : Bᴴ = -B := by
        ext i j
        simp only [B, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.neg_apply, smul_eq_mul, star_mul', star_add, star_neg, Complex.star_def, map_div₀,
          Complex.conj_I, map_ofNat, starRingEnd_self_apply]
        ring
      have hBtr : B.trace = 0 := by
        simp only [B, Matrix.trace_smul, Matrix.trace_add, M.2, trace_conjTranspose_zero M.2,
          add_zero, smul_zero]
      refine ⟨(⟨A, hAH, hAtr⟩, ⟨B, hBH, hBtr⟩), Subtype.ext ?_⟩
      ext i j
      simp only [complexify, A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(1 / 2) * (M.1 i j + M.1ᴴ i j) * hI2
  · intro p q
    simp only [complexify, lieBracket, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
