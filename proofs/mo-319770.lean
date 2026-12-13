import OMAStatements.S_mo_319770
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Fin

open scoped Matrix

private lemma conj_mem_su {n : ℕ} (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) ∈
      Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hA := A.2
  rw [Matrix.mem_specialUnitaryGroup_iff] at hA ⊢
  constructor
  · rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
    have hconj : ((A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ))ᴴ =
        (A : Matrix (Fin n) (Fin n) ℂ)ᴴ.map (starRingEnd ℂ) := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    change (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        ((A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ))ᴴ = 1
    rw [hconj]
    have hmul : (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        (A : Matrix (Fin n) (Fin n) ℂ)ᴴ.map (starRingEnd ℂ) =
        ((A : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ)ᴴ).map (starRingEnd ℂ) := by
      exact (RingHom.map_mul (RingHom.mapMatrix (starRingEnd ℂ)) _ _).symm
    have hAu : (A : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := hA.1
    rw [hmul, hAu]
    exact RingHom.map_one (RingHom.mapMatrix (starRingEnd ℂ))
  · change ((RingHom.mapMatrix (starRingEnd ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)).det = 1
    rw [← RingHom.map_det (starRingEnd ℂ), hA.2, map_one]

private def suConj (n : ℕ) : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  toFun A := ⟨(A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), conj_mem_su A⟩
  invFun A := ⟨(A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), conj_mem_su A⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp
  right_inv A := by
    apply Subtype.ext
    ext i j
    simp
  map_mul' A B := by
    apply Subtype.ext
    exact RingHom.map_mul (RingHom.mapMatrix (starRingEnd ℂ)) _ _

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem OMA.solution : type_of% @OMA.S_mo_319770.main := by
  constructor
  · intro n
    refine ⟨suConj n, fun _ => rfl, fun A => ?_⟩
    apply Subtype.ext
    ext i j
    simp [suConj]
  · let Jmat : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    have hJmem : Jmat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      constructor
      · rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      · simp [Jmat, Matrix.det_fin_two]
    let J : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨Jmat, hJmem⟩
    refine ⟨J, fun A => ?_⟩
    have hA := A.2
    rw [Matrix.mem_specialUnitaryGroup_iff] at hA
    have hAu : (A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hA.1
    have hadj : Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ) =
        (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      calc
        Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ)
            = Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ) *
                ((A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
              rw [hAu, Matrix.mul_one]
        _ = (Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)) *
              (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [Matrix.mul_assoc]
        _ = ((A : Matrix (Fin 2) (Fin 2) ℂ).det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
              (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [Matrix.adjugate_mul]
        _ = (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hA.2, one_smul, Matrix.one_mul]
    have h00 : star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
      have h := congrFun (congrFun hadj 0) 0
      simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h.symm
    have h01 : star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = -(A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
      have h := congrFun (congrFun hadj 1) 0
      simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h.symm
    have h10 : star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = -(A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
      have h := congrFun (congrFun hadj 0) 1
      simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h.symm
    have h11 : star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      have h := congrFun (congrFun hadj 1) 1
      simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h.symm
    have hJinv : ((J⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Jmatᴴ := rfl
    change Jmat * (A : Matrix (Fin 2) (Fin 2) ℂ) *
        ((J⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)
    rw [hJinv]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · exact h00.symm
    · exact h01.symm
    · exact h10.symm
    · exact h11.symm
