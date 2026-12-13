import OMAStatements.S_mo_279391
import Mathlib.LinearAlgebra.Matrix.Adjugate

open OMA.S_mo_279391

private lemma su2_sq_eq_one (A : SU2) (hA : A * A = 1) :
    A.1.1 = 1 ∨ A.1.1 = -1 := by
  have hmul : A.1.1 * A.1.1 = 1 := congrArg (fun x : SU2 => x.1.1) hA
  have hdet : A.1.1.det = 1 := A.2
  have hadj : A.1.1.adjugate = A.1.1 := by
    have h1 : A.1.1.adjugate * A.1.1 = 1 := by
      rw [Matrix.adjugate_mul, hdet, one_smul]
    calc A.1.1.adjugate = A.1.1.adjugate * (A.1.1 * A.1.1) := by rw [hmul, Matrix.mul_one]
      _ = (A.1.1.adjugate * A.1.1) * A.1.1 := by rw [Matrix.mul_assoc]
      _ = A.1.1 := by rw [h1, Matrix.one_mul]
  have h00 := congrFun (congrFun hadj 0) 0
  have h01 := congrFun (congrFun hadj 0) 1
  have h10 := congrFun (congrFun hadj 1) 0
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h10
  have hz01 : A.1.1 0 1 = 0 := by
    have : A.1.1 0 1 + A.1.1 0 1 = 0 := by
      calc A.1.1 0 1 + A.1.1 0 1 = -(A.1.1 0 1) + A.1.1 0 1 := by rw [h01]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp (by rw [two_mul]; exact this)).resolve_left two_ne_zero
  have hz10 : A.1.1 1 0 = 0 := by
    have : A.1.1 1 0 + A.1.1 1 0 = 0 := by
      calc A.1.1 1 0 + A.1.1 1 0 = -(A.1.1 1 0) + A.1.1 1 0 := by rw [h10]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp (by rw [two_mul]; exact this)).resolve_left two_ne_zero
  have hsq : A.1.1 0 0 * A.1.1 0 0 = 1 := by
    rw [Matrix.det_fin_two, hz01, hz10, h00] at hdet
    simpa using hdet
  have hpm : A.1.1 0 0 = 1 ∨ A.1.1 0 0 = -1 := sq_eq_one_iff.mp (by simpa [sq] using hsq)
  rcases hpm with h1 | hm1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h1, hz01, hz10]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, hm1, hz01, hz10]

private def mkSO3 (d : Fin 3 → ℝ) (hd : ∀ i, d i * d i = 1) (hdet : d 0 * d 1 * d 2 = 1) : SO3 :=
  ⟨⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, hd]
    · simp [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, h]⟩, by
    change (Matrix.diagonal d).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact hdet⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279391.main) := by
  rintro ⟨e⟩
  let D1 : SO3 := mkSO3 ![-1, -1, 1] (by intro i; fin_cases i <;> simp) (by simp)
  let D2 : SO3 := mkSO3 ![1, -1, -1] (by intro i; fin_cases i <;> simp) (by simp)
  have hD1_sq : D1 * D1 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D1, mkSO3, Matrix.mul_apply, Fin.sum_univ_three]
  have hD2_sq : D2 * D2 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D2, mkSO3, Matrix.mul_apply, Fin.sum_univ_three]
  have hD1_ne : D1 ≠ 1 := by
    intro h
    have h0 := congrFun (congrFun (congrArg (fun x : SO3 => x.1.1) h) 0) 0
    simp [D1, mkSO3] at h0
    norm_num at h0
  have hD2_ne : D2 ≠ 1 := by
    intro h
    have h2 := congrFun (congrFun (congrArg (fun x : SO3 => x.1.1) h) 2) 2
    simp [D2, mkSO3] at h2
    norm_num at h2
  have hD12 : D1 ≠ D2 := by
    intro h
    have h0 := congrFun (congrFun (congrArg (fun x : SO3 => x.1.1) h) 0) 0
    simp [D1, D2, mkSO3] at h0
    norm_num at h0
  let A1 : SU2 := e.symm D1
  let A2 : SU2 := e.symm D2
  have hA1_sq : A1 * A1 = 1 := by
    rw [← map_mul, hD1_sq, map_one]
  have hA2_sq : A2 * A2 = 1 := by
    rw [← map_mul, hD2_sq, map_one]
  have hA1_ne : A1 ≠ 1 := fun h => hD1_ne (by simpa [A1] using congrArg e h)
  have hA2_ne : A2 ≠ 1 := fun h => hD2_ne (by simpa [A2] using congrArg e h)
  have hA1_neg : A1.1.1 = -1 := (su2_sq_eq_one A1 hA1_sq).resolve_left fun h =>
    hA1_ne (Subtype.ext (Subtype.ext h))
  have hA2_neg : A2.1.1 = -1 := (su2_sq_eq_one A2 hA2_sq).resolve_left fun h =>
    hA2_ne (Subtype.ext (Subtype.ext h))
  have hA12 : A1 = A2 := Subtype.ext (Subtype.ext (hA1_neg.trans hA2_neg.symm))
  exact hD12 (by simpa [A1, A2] using congrArg e hA12)
