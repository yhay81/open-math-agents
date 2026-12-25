import OMAStatements.S_mo_278981
import Mathlib

open OMA.S_mo_278981 in
theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have hstar_det : star H.det = H.det := by
    calc star H.det = ((starRingEnd ℂ).mapMatrix H).det := RingHom.map_det (starRingEnd ℂ) H
      _ = ((starRingEnd ℂ).mapMatrix H).transpose.det := (Matrix.det_transpose _).symm
      _ = H.conjTranspose.det := rfl
      _ = H.det := by rw [hH.eq]
  have him0 : H.det.im = 0 := Complex.conj_eq_iff_im.mp hstar_det
  refine ⟨him0, ?_⟩
  let e : Fin m ⊕ Fin m ≃ Fin m × Fin 2 :=
    { toFun := fun x => x.elim (fun i => (i, 0)) (fun i => (i, 1))
      invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := fun x => by cases x <;> simp
      right_inv := fun ⟨i, b⟩ => by fin_cases b <;> simp }
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.reindex e.symm e.symm ((Hreal H).map Complex.ofRealHom)
  let P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • 1) 1 ((-Complex.I) • 1)
  let Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.fromBlocks ((1 / 2 : ℂ) • 1) ((1 / 2 : ℂ) • 1) ((-(Complex.I / 2)) • 1) ((Complex.I / 2) • 1)
  have hPQ : P * Q = 1 := by
    simp only [P, Q, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_smul, smul_smul, ← add_smul]
    have h00 : (1 / 2 : ℂ) + -(Complex.I / 2) * Complex.I = 1 := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I
    have h01 : (1 / 2 : ℂ) + (Complex.I / 2) * Complex.I = 0 := by
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    have h10 : (1 / 2 : ℂ) + -(Complex.I / 2) * -Complex.I = 0 := by
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    have h11 : (1 / 2 : ℂ) + (Complex.I / 2) * -Complex.I = 1 := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I
    rw [h00, h01, h10, h11]
    simp [Matrix.fromBlocks_one]
  have hM_eq : M = Matrix.fromBlocks (H.map fun z => (z.re : ℂ)) (H.map fun z => (-z.im : ℂ))
      (H.map fun z => (z.im : ℂ)) (H.map fun z => (z.re : ℂ)) := by
    ext x y
    cases x <;> cases y <;> simp [M, e, Hreal, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hPMQ : P * M * Q = Matrix.fromBlocks H 0 0 ((starRingEnd ℂ).mapMatrix H) := by
    rw [hM_eq]
    simp only [P, Q, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    ext x y
    cases x <;> cases y <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
        RingHom.mapMatrix_apply, smul_eq_mul]
    all_goals
      try simp only [Complex.ofReal_neg]
      apply Complex.ext <;> simp [Complex.I_re, Complex.I_im] <;> ring
  have hdet_eq : ((Hreal H).det : ℂ) = (H.det.re : ℂ) ^ 2 := by
    have h1 : M.det = ((Hreal H).det : ℂ) := by
      rw [Matrix.det_reindex_self]
      exact (RingHom.map_det Complex.ofRealHom (Hreal H)).symm
    have h2 : (P * M * Q).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPQ,
        Matrix.det_one, one_mul]
    rw [← h1, ← h2, hPMQ, Matrix.det_fromBlocks_zero₁₂, ← RingHom.map_det (starRingEnd ℂ) H]
    change H.det * star H.det = (H.det.re : ℂ) ^ 2
    rw [hstar_det]
    have hre : H.det = (H.det.re : ℂ) := Complex.ext rfl (by simpa using him0)
    rw [hre]; simp [Complex.ofReal_re, sq]
  exact_mod_cast hdet_eq
