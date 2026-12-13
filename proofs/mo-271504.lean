import OMAStatements.S_mo_271504
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic

open scoped Matrix
open OMA.S_mo_271504

private def cayley : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -Complex.I; 1, Complex.I]

private noncomputable def cayleyInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹; Complex.I * (2 : ℂ)⁻¹, -(Complex.I * (2 : ℂ)⁻¹)]

private lemma cayley_mul_inv : cayley * cayleyInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayley, cayleyInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> norm_num

private lemma cayleyInv_mul : cayleyInv * cayley = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayley, cayleyInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> norm_num

private noncomputable def toMatC (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.map Complex.ofReal

private lemma toMatC_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    toMatC (A * B) = toMatC A * toMatC B := by
  ext i j
  simp [toMatC, Matrix.mul_apply, Fin.sum_univ_two]

private lemma toMatC_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (toMatC A).det = (A.det : ℂ) := by
  simp [toMatC, Matrix.det_fin_two]

private noncomputable def forwardMat (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cayley * toMatC A * cayleyInv

private lemma forwardMat_det (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (forwardMat A.1).det = 1 := by
  unfold forwardMat
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (cayley.det), mul_assoc, ← Matrix.det_mul,
    cayley_mul_inv, Matrix.det_one, mul_one, toMatC_det, A.2]
  simp

private lemma forwardMat_herm (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (forwardMat A.1)ᴴ * hermForm * forwardMat A.1 = hermForm := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [forwardMat, hermForm, cayley, cayleyInv, toMatC, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue] <;>
    apply Complex.ext <;>
    simp <;>
    nlinarith [hdet]

private lemma su11_entries (B : SU11) :
    B.1.1 1 1 = starRingEnd ℂ (B.1.1 0 0) ∧ B.1.1 1 0 = starRingEnd ℂ (B.1.1 0 1) := by
  have hH : B.1.1ᴴ * hermForm * B.1.1 = hermForm := B.2
  have hH2 : hermForm * hermForm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermForm, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv_eq : hermForm * B.1.1ᴴ * hermForm = Matrix.adjugate B.1.1 := by
    have hmul : (hermForm * B.1.1ᴴ * hermForm) * B.1.1 = 1 := by
      calc (hermForm * B.1.1ᴴ * hermForm) * B.1.1
          = hermForm * (B.1.1ᴴ * hermForm * B.1.1) := by simp only [Matrix.mul_assoc]
        _ = hermForm * hermForm := by rw [hH]
        _ = 1 := hH2
    have hadj : B.1.1 * Matrix.adjugate B.1.1 = 1 := by
      rw [Matrix.mul_adjugate, B.1.2, one_smul]
    calc hermForm * B.1.1ᴴ * hermForm
        = (hermForm * B.1.1ᴴ * hermForm) * (B.1.1 * Matrix.adjugate B.1.1) := by
            rw [hadj, Matrix.mul_one]
      _ = ((hermForm * B.1.1ᴴ * hermForm) * B.1.1) * Matrix.adjugate B.1.1 := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.adjugate B.1.1 := by rw [hmul, Matrix.one_mul]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hinv_eq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hinv_eq
  simp only [hermForm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h00 h01
  constructor
  · simpa using h00.symm
  · have : -(starRingEnd ℂ (B.1.1 1 0)) = -(B.1.1 0 1) := by simpa using h01
    have h2 : starRingEnd ℂ (B.1.1 1 0) = B.1.1 0 1 := neg_inj.mp this
    simpa using congrArg (starRingEnd ℂ) h2

private noncomputable def backMat (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (cayleyInv * B * cayley).map Complex.re

private lemma toMatC_backMat (B : SU11) : toMatC (backMat B.1.1) = cayleyInv * B.1.1 * cayley := by
  obtain ⟨h11, h10⟩ := su11_entries B
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [toMatC, backMat, cayley, cayleyInv, Matrix.map_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, h11, h10] <;>
    apply Complex.ext <;>
    simp <;>
    ring

private lemma backMat_det (B : SU11) : (backMat B.1.1).det = 1 := by
  have h1 : ((backMat B.1.1).det : ℂ) = 1 := by
    rw [← toMatC_det, toMatC_backMat, Matrix.det_mul, Matrix.det_mul, mul_comm cayleyInv.det,
      mul_assoc, ← Matrix.det_mul, cayleyInv_mul, Matrix.det_one, mul_one, B.1.2]
  exact Complex.ofReal_injective (by simpa using h1)

theorem OMA.solution : type_of% @OMA.S_mo_271504.main := by
  refine ⟨{
    toFun := fun A => ⟨⟨forwardMat A.1, forwardMat_det A⟩, forwardMat_herm A⟩
    invFun := fun B => ⟨backMat B.1.1, backMat_det B⟩
    left_inv := fun A => by
      apply Subtype.ext
      have h : toMatC (backMat (forwardMat A.1)) = toMatC A.1 := by
        rw [toMatC_backMat ⟨⟨forwardMat A.1, forwardMat_det A⟩, forwardMat_herm A⟩]
        dsimp only [forwardMat]
        calc cayleyInv * (cayley * toMatC A.1 * cayleyInv) * cayley
            = (cayleyInv * cayley) * toMatC A.1 * (cayleyInv * cayley) := by
                simp only [Matrix.mul_assoc]
          _ = toMatC A.1 := by rw [cayleyInv_mul, Matrix.one_mul, Matrix.mul_one]
      ext i j
      exact Complex.ofReal_injective (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h)
    right_inv := fun B => by
      apply Subtype.ext
      apply Subtype.ext
      change forwardMat (backMat B.1.1) = B.1.1
      rw [forwardMat, toMatC_backMat B]
      calc cayley * (cayleyInv * B.1.1 * cayley) * cayleyInv
          = (cayley * cayleyInv) * B.1.1 * (cayley * cayleyInv) := by
              simp only [Matrix.mul_assoc]
        _ = B.1.1 := by rw [cayley_mul_inv, Matrix.one_mul, Matrix.mul_one]
    map_mul' := fun A₁ A₂ => by
      apply Subtype.ext
      apply Subtype.ext
      change forwardMat (A₁.1 * A₂.1) = forwardMat A₁.1 * forwardMat A₂.1
      unfold forwardMat
      rw [toMatC_mul]
      calc cayley * (toMatC A₁.1 * toMatC A₂.1) * cayleyInv
          = cayley * toMatC A₁.1 * (cayleyInv * cayley) * toMatC A₂.1 * cayleyInv := by
              rw [cayleyInv_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = (cayley * toMatC A₁.1 * cayleyInv) * (cayley * toMatC A₂.1 * cayleyInv) := by
              simp only [Matrix.mul_assoc]
  }⟩
