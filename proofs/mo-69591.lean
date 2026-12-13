import OMAStatements.S_mo_69591
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Ring.Real

open OMA.S_mo_69591 Matrix

private lemma so3_mul_transpose (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A.1 * A.1ᵀ = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1
  simpa [Matrix.mem_orthogonalGroup_iff] using h

private lemma so3_transpose_mul (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A.1ᵀ * A.1 = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1
  simpa [Matrix.mem_orthogonalGroup_iff'] using h

private lemma so3_det (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A.1.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2

private lemma so3_adjugate (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A.1.adjugate = A.1ᵀ := by
  calc
    A.1.adjugate = A.1.adjugate * 1 := (Matrix.mul_one _).symm
    _ = A.1.adjugate * (A.1 * A.1ᵀ) := by rw [so3_mul_transpose]
    _ = (A.1.adjugate * A.1) * A.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (A.1.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A.1ᵀ := by rw [Matrix.adjugate_mul]
    _ = A.1ᵀ := by rw [so3_det, one_smul, Matrix.one_mul]

private lemma det_add_one_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M + 1).det = M.det + Matrix.trace M.adjugate + Matrix.trace M + 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.adjugate_apply,
    Matrix.det_fin_three]
  ring

private lemma so3_det_add_one (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (A.1 + 1).det = 2 * (Matrix.trace A.1 + 1) := by
  rw [det_add_one_fin_three, so3_det, so3_adjugate, Matrix.trace_transpose]
  ring

/-- Skew-symmetric `3 × 3` matrix constructed from `v = (v 0, v 1, v 2) : Fin 3 → ℝ`. -/
private def skewMat (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

private lemma skewMat_transpose (v : Fin 3 → ℝ) : (skewMat v)ᵀ = -skewMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMat]

private lemma det_one_sub_skewMat (v : Fin 3 → ℝ) :
    (1 - skewMat v).det = 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [skewMat]
  ring

private lemma det_one_sub_skewMat_pos (v : Fin 3 → ℝ) :
    0 < (1 - skewMat v).det := by
  rw [det_one_sub_skewMat]
  positivity

private lemma det_one_add_skewMat (v : Fin 3 → ℝ) :
    (1 + skewMat v).det = 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [skewMat]
  ring

/-- Inverse Cayley map `ℝ^3 → SO(3) \ C`: `v ↦ (I + S(v)) (I - S(v))⁻¹`. -/
private noncomputable def cayleyInvMat (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + skewMat v) * (1 - skewMat v)⁻¹

private lemma cayleyInvMat_mem_so3 (v : Fin 3 → ℝ) :
    cayleyInvMat v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hdet_ne : (1 - skewMat v).det ≠ 0 := ne_of_gt (det_one_sub_skewMat_pos v)
  have hunit : IsUnit (1 - skewMat v).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hcomm : (1 + skewMat v) * (1 - skewMat v) = (1 - skewMat v) * (1 + skewMat v) := by
    noncomm_ring
  have hT_add : (1 + skewMat v)ᵀ = 1 - skewMat v := by
    rw [Matrix.transpose_add, Matrix.transpose_one, skewMat_transpose, sub_eq_add_neg]
  have hT_sub : (1 - skewMat v)ᵀ = 1 + skewMat v := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, skewMat_transpose, sub_neg_eq_add]
  have hT_inv : ((1 - skewMat v)⁻¹)ᵀ = (1 + skewMat v)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hT_sub]
  have hdet_add_ne : (1 + skewMat v).det ≠ 0 := by
    rw [det_one_add_skewMat]; positivity
  have hunit_add : IsUnit (1 + skewMat v).det := isUnit_iff_ne_zero.mpr hdet_add_ne
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    change cayleyInvMat v * (cayleyInvMat v)ᵀ = 1
    simp only [cayleyInvMat, Matrix.transpose_mul, hT_add, hT_inv]
    have hcomm2 : (1 + skewMat v)⁻¹ * (1 - skewMat v) = (1 - skewMat v) * (1 + skewMat v)⁻¹ := by
      calc
        (1 + skewMat v)⁻¹ * (1 - skewMat v)
            = (1 + skewMat v)⁻¹ * ((1 - skewMat v) * ((1 + skewMat v) * (1 + skewMat v)⁻¹)) := by
              rw [Matrix.mul_nonsing_inv _ hunit_add, Matrix.mul_one]
        _ = (1 + skewMat v)⁻¹ * (((1 - skewMat v) * (1 + skewMat v)) * (1 + skewMat v)⁻¹) := by
              rw [Matrix.mul_assoc (1 - skewMat v)]
        _ = (1 + skewMat v)⁻¹ * (((1 + skewMat v) * (1 - skewMat v)) * (1 + skewMat v)⁻¹) := by
              rw [hcomm]
        _ = ((1 + skewMat v)⁻¹ * (1 + skewMat v)) * ((1 - skewMat v) * (1 + skewMat v)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = (1 - skewMat v) * (1 + skewMat v)⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hunit_add, Matrix.one_mul]
    calc
      (1 + skewMat v) * (1 - skewMat v)⁻¹ * ((1 + skewMat v)⁻¹ * (1 - skewMat v))
          = (1 + skewMat v) * ((1 - skewMat v)⁻¹ * ((1 - skewMat v) * (1 + skewMat v)⁻¹)) := by
            rw [hcomm2, Matrix.mul_assoc]
      _ = (1 + skewMat v) * (((1 - skewMat v)⁻¹ * (1 - skewMat v)) * (1 + skewMat v)⁻¹) := by
            rw [Matrix.mul_assoc]
      _ = (1 + skewMat v) * (1 + skewMat v)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv _ hunit_add
  · simp only [cayleyInvMat, Matrix.det_mul, Matrix.det_nonsing_inv, det_one_add_skewMat,
      det_one_sub_skewMat, Ring.inverse_eq_inv']
    have hpos : (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hpos

private lemma cayleyInvMat_add_one (v : Fin 3 → ℝ) :
    cayleyInvMat v + 1 = (2 : ℝ) • (1 - skewMat v)⁻¹ := by
  have hunit : IsUnit (1 - skewMat v).det := isUnit_iff_ne_zero.mpr (ne_of_gt (det_one_sub_skewMat_pos v))
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 - skewMat v) * (1 - skewMat v)⁻¹ :=
    (Matrix.mul_nonsing_inv _ hunit).symm
  calc
    cayleyInvMat v + 1
        = (1 + skewMat v) * (1 - skewMat v)⁻¹ + (1 - skewMat v) * (1 - skewMat v)⁻¹ := by
          rw [cayleyInvMat, ← h1]
    _ = ((1 + skewMat v) + (1 - skewMat v)) * (1 - skewMat v)⁻¹ := (Matrix.add_mul _ _ _).symm
    _ = ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (1 - skewMat v)⁻¹ := by
          congr 1; ext i j; simp; ring
    _ = (2 : ℝ) • (1 - skewMat v)⁻¹ := by
          rw [Matrix.smul_mul, Matrix.one_mul]

private lemma cayleyInvMat_not_mem_cut (v : Fin 3 → ℝ) :
    (⟨cayleyInvMat v, cayleyInvMat_mem_so3 v⟩ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∉ branchCut := by
  intro hmem
  have hdet0 : (cayleyInvMat v + 1).det = 0 := by
    have h := so3_det_add_one ⟨cayleyInvMat v, cayleyInvMat_mem_so3 v⟩
    change (cayleyInvMat v + 1).det = 2 * (Matrix.trace (cayleyInvMat v) + 1) at h
    rw [h, hmem]
    ring
  rw [cayleyInvMat_add_one, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv'] at hdet0
  have hpos : 0 < (1 - skewMat v).det := det_one_sub_skewMat_pos v
  have hne : (2 : ℝ) ^ 3 * ((1 - skewMat v).det)⁻¹ ≠ 0 := by positivity
  exact hne hdet0

/-- Forward Cayley transform `SO(3) \ C → ℝ^3`: extract the 3 skew-symmetric coordinates of
`(A - I)(A + I)⁻¹`. -/
private noncomputable def cayleyFwd (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  let S := (A - 1) * (A + 1)⁻¹
  ![S 2 1, S 0 2, S 1 0]

private lemma cayley_skew (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hA : A ∉ branchCut) :
    ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ = -((A.1 - 1) * (A.1 + 1)⁻¹) := by
  have hdet_ne : (A.1 + 1).det ≠ 0 := by
    rw [so3_det_add_one]
    intro h0
    apply hA
    change Matrix.trace A.1 = -1
    linarith
  have hunit : IsUnit (A.1 + 1).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hT_unit : IsUnit (A.1ᵀ + 1).det := by
    have : A.1ᵀ + 1 = (A.1 + 1)ᵀ := by simp
    rw [this, Matrix.det_transpose]
    exact hunit
  have hkey : (A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ * (A.1 + 1) =
      -((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹) * (A.1 + 1)) := by
    have h1 : (A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ = (A.1ᵀ - 1) := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hT_unit, Matrix.one_mul]
    rw [h1, Matrix.mul_assoc (A.1ᵀ + 1), Matrix.mul_assoc (A.1 - 1),
      Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, so3_transpose_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hcancel_r : (A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ =
      -((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)) := by
    calc
      (A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ
          = ((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ * (A.1 + 1)) * (A.1 + 1)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      _ = (-((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹) * (A.1 + 1))) * (A.1 + 1)⁻¹ := by
            rw [hkey]
      _ = -((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)) := by
            rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  calc
    ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ
        = (A.1ᵀ + 1)⁻¹ * ((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹)ᵀ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT_unit, Matrix.one_mul]
    _ = (A.1ᵀ + 1)⁻¹ * (-((A.1ᵀ + 1) * ((A.1 - 1) * (A.1 + 1)⁻¹))) := by rw [hcancel_r]
    _ = -((A.1 - 1) * (A.1 + 1)⁻¹) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT_unit, Matrix.one_mul]

private lemma skewMat_cayleyFwd (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hA : A ∉ branchCut) :
    skewMat (cayleyFwd A.1) = (A.1 - 1) * (A.1 + 1)⁻¹ := by
  have hsk := cayley_skew A hA
  set S := (A.1 - 1) * (A.1 + 1)⁻¹
  have hij : ∀ i j : Fin 3, S j i = -S i j := fun i j => congrFun (congrFun hsk i) j
  have hdiag : ∀ i : Fin 3, S i i = 0 := fun i => by linarith [hij i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewMat, cayleyFwd, hdiag 0, hdiag 1, hdiag 2] <;>
    linarith [hij 0 1, hij 0 2, hij 1 2]

private lemma cayleyInvMat_cayleyFwd (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hA : A ∉ branchCut) :
    cayleyInvMat (cayleyFwd A.1) = A.1 := by
  have hdet_ne : (A.1 + 1).det ≠ 0 := by
    rw [so3_det_add_one]
    intro h0; apply hA; change Matrix.trace A.1 = -1; linarith
  have hunit : IsUnit (A.1 + 1).det := isUnit_iff_ne_zero.mpr hdet_ne
  rw [cayleyInvMat, skewMat_cayleyFwd A hA]
  set S := (A.1 - 1) * (A.1 + 1)⁻¹
  have h1sub : 1 - S = (2 : ℝ) • (A.1 + 1)⁻¹ := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = (A.1 + 1) * (A.1 + 1)⁻¹ :=
      (Matrix.mul_nonsing_inv _ hunit).symm
    calc
      1 - S = (A.1 + 1) * (A.1 + 1)⁻¹ - (A.1 - 1) * (A.1 + 1)⁻¹ := by rw [← h1]
      _ = ((A.1 + 1) - (A.1 - 1)) * (A.1 + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (A.1 + 1)⁻¹ := by
            congr 1; ext i j; simp; ring
      _ = (2 : ℝ) • (A.1 + 1)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h1add : 1 + S = (2 : ℝ) • (A.1 * (A.1 + 1)⁻¹) := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = (A.1 + 1) * (A.1 + 1)⁻¹ :=
      (Matrix.mul_nonsing_inv _ hunit).symm
    calc
      1 + S = (A.1 + 1) * (A.1 + 1)⁻¹ + (A.1 - 1) * (A.1 + 1)⁻¹ := by rw [← h1]
      _ = ((A.1 + 1) + (A.1 - 1)) * (A.1 + 1)⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = ((2 : ℝ) • A.1) * (A.1 + 1)⁻¹ := by
            congr 1; ext i j; simp; ring
      _ = (2 : ℝ) • (A.1 * (A.1 + 1)⁻¹) := by rw [Matrix.smul_mul]
  have h1sub_inv : (1 - S)⁻¹ = ((2 : ℝ)⁻¹) • (A.1 + 1) := by
    apply Matrix.inv_eq_right_inv
    rw [h1sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul, Matrix.nonsing_inv_mul _ hunit]
  rw [h1add, h1sub_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]

private lemma cayleyFwd_cayleyInvMat (v : Fin 3 → ℝ) :
    cayleyFwd (cayleyInvMat v) = v := by
  have hunit : IsUnit (1 - skewMat v).det := isUnit_iff_ne_zero.mpr (ne_of_gt (det_one_sub_skewMat_pos v))
  have hadd : cayleyInvMat v + 1 = (2 : ℝ) • (1 - skewMat v)⁻¹ := cayleyInvMat_add_one v
  have hsub : cayleyInvMat v - 1 = (2 : ℝ) • (skewMat v * (1 - skewMat v)⁻¹) := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 - skewMat v) * (1 - skewMat v)⁻¹ :=
      (Matrix.mul_nonsing_inv _ hunit).symm
    calc
      cayleyInvMat v - 1
          = (1 + skewMat v) * (1 - skewMat v)⁻¹ - (1 - skewMat v) * (1 - skewMat v)⁻¹ := by
            rw [cayleyInvMat, ← h1]
      _ = ((1 + skewMat v) - (1 - skewMat v)) * (1 - skewMat v)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = ((2 : ℝ) • skewMat v) * (1 - skewMat v)⁻¹ := by
            congr 1; ext i j; simp; ring
      _ = (2 : ℝ) • (skewMat v * (1 - skewMat v)⁻¹) := by rw [Matrix.smul_mul]
  have hadd_inv : (cayleyInvMat v + 1)⁻¹ = ((2 : ℝ)⁻¹) • (1 - skewMat v) := by
    apply Matrix.inv_eq_right_inv
    rw [hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul, Matrix.nonsing_inv_mul _ hunit]
  have hS : (cayleyInvMat v - 1) * (cayleyInvMat v + 1)⁻¹ = skewMat v := by
    rw [hsub, hadd_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  unfold cayleyFwd
  rw [hS]
  ext i
  fin_cases i <;> simp [skewMat]

private lemma continuous_nonsing_inv_on {X : Type} [TopologicalSpace X]
    {f : X → Matrix (Fin 3) (Fin 3) ℝ} (hf : Continuous f) (hdet : ∀ x, (f x).det ≠ 0) :
    Continuous (fun x => (f x)⁻¹) := by
  have heq : (fun x => (f x)⁻¹) = fun x => ((f x).det)⁻¹ • (f x).adjugate := by
    ext x i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hf.matrix_det.inv₀ hdet).smul hf.matrix_adjugate

theorem OMA.solution : type_of% @OMA.S_mo_69591.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. branchCut is closed
    exact isClosed_singleton.preimage continuous_subtype_val.matrix_trace
  · -- 2. A ∈ branchCut ↔ ∃ v ≠ 0, A *ᵥ v = -v
    intro A
    constructor
    · intro hmem
      have hdet0 : (A.1 + 1).det = 0 := by
        rw [so3_det_add_one, hmem]; ring
      obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      refine ⟨v, hv0, ?_⟩
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    · rintro ⟨v, hv0, hmul⟩
      have hmul0 : (A.1 + 1) *ᵥ v = 0 := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, hmul, neg_add_cancel]
      have hdet0 : (A.1 + 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hmul0⟩
      rw [so3_det_add_one] at hdet0
      change Matrix.trace A.1 = -1
      linarith
  · -- 3. SO(3) \ branchCut ≃ₜ (Fin 3 → ℝ) via Cayley transform
    refine ⟨{
      toFun := fun A => cayleyFwd A.1.1
      invFun := fun v => ⟨⟨cayleyInvMat v, cayleyInvMat_mem_so3 v⟩, cayleyInvMat_not_mem_cut v⟩
      left_inv := fun A => by
        apply Subtype.ext
        apply Subtype.ext
        exact cayleyInvMat_cayleyFwd A.1 A.2
      right_inv := fun v => cayleyFwd_cayleyInvMat v
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
    · have hA : Continuous (fun A : { A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } => A.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hA_add : Continuous (fun A : { A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } => A.1.1 + 1) :=
        hA.add continuous_const
      have hA_sub : Continuous (fun A : { A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } => A.1.1 - 1) :=
        hA.sub continuous_const
      have hinv : Continuous (fun A : { A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } => (A.1.1 + 1)⁻¹) :=
        continuous_nonsing_inv_on hA_add (fun A => by
          rw [so3_det_add_one]
          intro h0
          apply A.2
          change Matrix.trace A.1.1 = -1
          linarith)
      have hS : Continuous (fun A : { A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } =>
          (A.1.1 - 1) * (A.1.1 + 1)⁻¹) := hA_sub.matrix_mul hinv
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact hS.matrix_elem 2 1
      · exact hS.matrix_elem 0 2
      · exact hS.matrix_elem 1 0
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hskew : Continuous skewMat := by
        refine continuous_matrix fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp only [skewMat, Fin.isValue, Matrix.of_apply]
        · exact continuous_const
        · exact (continuous_apply 2).neg
        · exact continuous_apply 1
        · exact continuous_apply 2
        · exact continuous_const
        · exact (continuous_apply 0).neg
        · exact (continuous_apply 1).neg
        · exact continuous_apply 0
        · exact continuous_const
      have hinv : Continuous (fun v : Fin 3 → ℝ => (1 - skewMat v)⁻¹) :=
        continuous_nonsing_inv_on (continuous_const.sub hskew)
          (fun v => ne_of_gt (det_one_sub_skewMat_pos v))
      exact (continuous_const.add hskew).matrix_mul hinv
