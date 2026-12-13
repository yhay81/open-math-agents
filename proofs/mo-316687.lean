import OMAStatements.S_mo_316687
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Complex.BigOperators

open OMA.S_mo_316687
open scoped Matrix

private lemma realify_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    realify (U * V) = realify U * realify V := by
  simp only [realify, Matrix.fromBlocks_multiply]
  congr 1
  · ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply,
      Complex.re_sum, Complex.mul_re, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  · ext i j
    simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
      Complex.im_sum, Complex.mul_im, mul_neg, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  · ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
      Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
    ring
  · ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply,
      Complex.re_sum, Complex.mul_re, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring

private lemma realify_one {n : ℕ} :
    realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [realify, ← Matrix.fromBlocks_one]
  congr 1
  · ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · ext i j; by_cases h : i = j <;> simp [h]
  · ext i j; by_cases h : i = j <;> simp [h]
  · ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma realify_conjTranspose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    realify (star U) = (realify U)ᵀ := by
  simp only [realify, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_transpose]
  congr 1 <;> (ext i j; simp)

theorem OMA.solution : type_of% @OMA.S_mo_316687.main := by
  intro n
  refine ⟨?_, realify_one, realify_mul, ?_⟩
  · intro U V h
    ext i j
    have hre := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    have him := congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
    simp only [realify, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.map_apply] at hre him
    exact Complex.ext hre him
  · intro U hU
    have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have horth : realify U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      rw [← realify_conjTranspose, ← realify_mul, hUU, realify_one]
    refine ⟨horth, ?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    change Complex.ofRealHom (realify U).det = 1
    rw [RingHom.map_det Complex.ofRealHom]
    let A : Matrix (Fin n) (Fin n) ℂ := (U.map Complex.re).map Complex.ofReal
    let B : Matrix (Fin n) (Fin n) ℂ := (U.map Complex.im).map Complex.ofReal
    have hAB_add : A + Complex.I • B = U := by
      ext i j; simp [A, B, Complex.re_add_im, mul_comm Complex.I]
    have hAB_sub : A - Complex.I • B = U.map star := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, A, B, smul_eq_mul,
        Complex.star_def]
      apply Complex.ext <;> simp
    have hmap : Complex.ofRealHom.mapMatrix (realify U) = Matrix.fromBlocks A (-B) B A := by
      change (realify U).map Complex.ofReal = Matrix.fromBlocks A (-B) B A
      simp only [realify, Matrix.fromBlocks_map, A, B]
      congr 1
      ext i j; simp
    let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      Matrix.fromBlocks 1 (Complex.I • 1) (Complex.I • 1) 1
    let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      Matrix.fromBlocks ((1 / 2 : ℂ) • 1) (-(Complex.I / 2) • 1)
        (-(Complex.I / 2) • 1) ((1 / 2 : ℂ) • 1)
    have hQP : Q * P = 1 := by
      simp only [Q, P, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1 <;> (ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> (ring_nf; try simp [Complex.I_sq]; try ring))
    have hconj : Q * Complex.ofRealHom.mapMatrix (realify U) * P =
        Matrix.fromBlocks (U.map star) 0 0 U := by
      rw [hmap]
      simp only [Q, P, Matrix.fromBlocks_multiply]
      congr 1
      · rw [← hAB_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply, smul_eq_mul]
        ring_nf
        simp [Complex.I_sq]
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply, smul_eq_mul]
        ring_nf
        simp [Complex.I_sq]
      · ext i j
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply, smul_eq_mul]
        ring_nf
        simp [Complex.I_sq]
      · rw [← hAB_add]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply, smul_eq_mul]
        ring_nf
        simp [Complex.I_sq]
        ring
    have hdet_eq : (Complex.ofRealHom.mapMatrix (realify U)).det = (U.map star).det * U.det := by
      have h1 := congrArg Matrix.det hconj
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at h1
      have hQPdet : Q.det * P.det = 1 := by
        rw [← Matrix.det_mul, hQP, Matrix.det_one]
      calc (Complex.ofRealHom.mapMatrix (realify U)).det
          = (Q.det * P.det) * (Complex.ofRealHom.mapMatrix (realify U)).det := by
            rw [hQPdet, one_mul]
        _ = Q.det * (Complex.ofRealHom.mapMatrix (realify U)).det * P.det := by ring
        _ = (U.map star).det * U.det := h1
    have hstar : (U.map star).det = (star U).det := by
      have ht : star U = (U.map star)ᵀ := rfl
      rw [ht, Matrix.det_transpose]
    rw [hdet_eq, hstar, ← Matrix.det_mul, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.det_one]
