import OMAStatements.S_mo_295199
import Mathlib.LinearAlgebra.Matrix.Adjugate

open OMA.S_mo_295199

private lemma mul_conj_eq (z : ℂ) : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) :=
  Complex.mul_conj z

private lemma conj_mul_eq (z : ℂ) : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

theorem OMA.solution : type_of% @OMA.S_mo_295199.main := by
  constructor
  · refine ⟨fun A B => Subtype.ext ?_⟩
    have hA : A.1 = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.det_fin_one] using A.2.2
    have hB : B.1 = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.det_fin_one] using B.2.2
    rw [hA, hB]
  · refine ⟨{
      toFun := fun z => ⟨!![z.1.1, -star z.1.2; z.1.2, star z.1.1], ?_⟩
      invFun := fun A => ⟨(A.1 0 0, A.1 1 0), ?_⟩
      left_inv := fun z => by
        ext <;> simp
      right_inv := fun A => ?_
    }⟩
    · have hz : (Complex.normSq z.1.1 : ℂ) + (Complex.normSq z.1.2 : ℂ) = 1 := by
        exact_mod_cast z.2
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
            mul_conj_eq, conj_mul_eq]
        · exact hz
        · ring
        · ring
        · rw [add_comm]; exact hz
      · simp [Matrix.det_fin_two, mul_conj_eq, conj_mul_eq]
        exact hz
    · have hu : star A.1 * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2.1
      have h00 := congrFun (congrFun hu 0) 0
      simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        Complex.star_def, conj_mul_eq] at h00
      exact_mod_cast h00
    · apply Subtype.ext
      have hu1 : A.1 * star A.1 = 1 := Matrix.mem_unitaryGroup_iff.mp A.2.1
      have hadj : A.1.adjugate = star A.1 := by
        have h1 : A.1.adjugate * A.1 = 1 := by
          rw [Matrix.adjugate_mul, A.2.2, one_smul]
        calc A.1.adjugate = A.1.adjugate * (A.1 * star A.1) := by rw [hu1, Matrix.mul_one]
          _ = (A.1.adjugate * A.1) * star A.1 := by rw [Matrix.mul_assoc]
          _ = star A.1 := by rw [h1, Matrix.one_mul]
      have h00 := congrFun (congrFun hadj 0) 0
      have h01 := congrFun (congrFun hadj 0) 1
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.star_apply] at h00 h01
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp only [Matrix.of_apply, Matrix.cons_val']
        simpa using congrArg Neg.neg h01.symm
      · simp
      · simp only [Matrix.of_apply, Matrix.cons_val']
        exact h00.symm
