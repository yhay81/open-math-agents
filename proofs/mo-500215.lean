import OMAStatements.S_mo_500215
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

open OMA.S_mo_500215 Matrix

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

private lemma so3_dot_mulVec (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (A.1 *ᵥ u) i * (A.1 *ᵥ v) i = ∑ i : Fin 3, u i * v i := by
  have h : (A.1 *ᵥ u) ⬝ᵥ (A.1 *ᵥ v) = u ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, so3_transpose_mul, Matrix.vecMul_one]
  simpa [dotProduct] using h

private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def frameMat (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match j with
    | 0 => u i
    | 1 => v i
    | 2 => cross3 u v i

private lemma frameMat_mem_so3 (x : UnitTangentS2) :
    frameMat x.1.1 x.1.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases x with ⟨⟨u, v⟩, hu, hv, huv⟩
  simp only [Fin.sum_univ_three] at hu hv huv
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, frameMat, cross3] <;>
      nlinarith
  · rw [Matrix.det_fin_three]
    simp only [frameMat, Matrix.of_apply, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith

private lemma frameMat_mulVec_e0 (u v : Fin 3 → ℝ) :
    frameMat u v *ᵥ ![1, 0, 0] = u := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameMat]

private lemma frameMat_mulVec_e1 (u v : Fin 3 → ℝ) :
    frameMat u v *ᵥ ![0, 1, 0] = v := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameMat]

private def basePt : UnitTangentS2 :=
  ⟨(![1, 0, 0], ![0, 1, 0]), by simp [Fin.sum_univ_three],
    by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three]⟩

private lemma so3_eq_frameMat (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A.1 = frameMat (A.1 *ᵥ ![1, 0, 0]) (A.1 *ᵥ ![0, 1, 0]) := by
  have hcol0 : A.1 *ᵥ ![1, 0, 0] = fun i => A.1 i 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol1 : A.1 *ᵥ ![0, 1, 0] = fun i => A.1 i 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol0, hcol1]
  have hadj : A.1.adjugate = A.1ᵀ := by
    calc
      A.1.adjugate = A.1.adjugate * 1 := (Matrix.mul_one _).symm
      _ = A.1.adjugate * (A.1 * A.1ᵀ) := by rw [so3_mul_transpose]
      _ = (A.1.adjugate * A.1) * A.1ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (A.1.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A.1ᵀ := by rw [Matrix.adjugate_mul]
      _ = A.1ᵀ := by rw [so3_det, one_smul, Matrix.one_mul]
  have hcol2 : ∀ i : Fin 3, A.1 i 2 = cross3 (fun r => A.1 r 0) (fun r => A.1 r 1) i := by
    intro i
    have h := congrFun (congrFun hadj 2) i
    simp only [Matrix.transpose_apply, Matrix.adjugate_apply, Matrix.det_fin_three,
      Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h
    fin_cases i <;> simp [cross3] at h ⊢ <;> linarith
  ext i j
  fin_cases j
  · rfl
  · rfl
  · exact hcol2 i

private def so3Act (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : UnitTangentS2) :
    UnitTangentS2 :=
  ⟨(A.1 *ᵥ x.1.1, A.1 *ᵥ x.1.2), by
    refine ⟨?_, ?_, ?_⟩
    · have h := so3_dot_mulVec A x.1.1 x.1.1
      simpa [sq] using h.trans (by simpa [sq] using x.2.1)
    · have h := so3_dot_mulVec A x.1.2 x.1.2
      simpa [sq] using h.trans (by simpa [sq] using x.2.2.1)
    · exact (so3_dot_mulVec A x.1.1 x.1.2).trans x.2.2.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_500215.main := by
  have hcompact : CompactSpace UnitTangentS2 := by
    let S : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      { x | (∑ i : Fin 3, x.1 i ^ 2 = 1) ∧
            (∑ i : Fin 3, x.2 i ^ 2 = 1) ∧
            (∑ i : Fin 3, x.1 i * x.2 i = 0) }
    have hS_closed : IsClosed S := by
      have h1 : IsClosed { x : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i : Fin 3, x.1 i ^ 2 = 1 } :=
        isClosed_singleton.preimage
          (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2)
      have h2 : IsClosed { x : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i : Fin 3, x.2 i ^ 2 = 1 } :=
        isClosed_singleton.preimage
          (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2)
      have h3 : IsClosed { x : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i : Fin 3, x.1 i * x.2 i = 0 } :=
        isClosed_singleton.preimage
          (continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
      exact h1.inter (h2.inter h3)
    have hbox : IsCompact ((Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub : S ⊆ (Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
      rintro ⟨u, v⟩ ⟨hu, hv, _⟩
      refine ⟨fun i _ => ?_, fun i _ => ?_⟩
      · have hle : u i ^ 2 ≤ 1 := by
          calc u i ^ 2 ≤ ∑ j : Fin 3, u j ^ 2 :=
                Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
            _ = 1 := hu
        constructor <;> nlinarith
      · have hle : v i ^ 2 ≤ 1 := by
          calc v i ^ 2 ≤ ∑ j : Fin 3, v j ^ 2 :=
                Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
            _ = 1 := hv
        constructor <;> nlinarith
    exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hS_closed hsub)
  refine ⟨hcompact, so3Act, fun A x => rfl, ?_, ?_, ?_⟩
  · -- Continuity of so3Act
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  · -- Simple transitivity
    intro x y
    let Fx : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨frameMat x.1.1 x.1.2, frameMat_mem_so3 x⟩
    let Fy : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨frameMat y.1.1 y.1.2, frameMat_mem_so3 y⟩
    let FxT : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨Fx.1ᵀ, by
        rw [Matrix.mem_specialOrthogonalGroup_iff]
        refine ⟨?_, by rw [Matrix.det_transpose, so3_det]⟩
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
        exact so3_transpose_mul Fx⟩
    let A0 : Matrix.specialOrthogonalGroup (Fin 3) ℝ := Fy * FxT
    refine ⟨A0, ?_, ?_⟩
    · apply Subtype.ext
      change ((Fy.1 * Fx.1ᵀ) *ᵥ x.1.1, (Fy.1 * Fx.1ᵀ) *ᵥ x.1.2) = y.1
      have hx1 : Fx.1ᵀ *ᵥ x.1.1 = ![1, 0, 0] := by
        calc
          Fx.1ᵀ *ᵥ x.1.1 = Fx.1ᵀ *ᵥ (Fx.1 *ᵥ ![1, 0, 0]) := by rw [frameMat_mulVec_e0]
          _ = (Fx.1ᵀ * Fx.1) *ᵥ ![1, 0, 0] := by rw [Matrix.mulVec_mulVec]
          _ = ![1, 0, 0] := by rw [so3_transpose_mul, Matrix.one_mulVec]
      have hx2 : Fx.1ᵀ *ᵥ x.1.2 = ![0, 1, 0] := by
        calc
          Fx.1ᵀ *ᵥ x.1.2 = Fx.1ᵀ *ᵥ (Fx.1 *ᵥ ![0, 1, 0]) := by rw [frameMat_mulVec_e1]
          _ = (Fx.1ᵀ * Fx.1) *ᵥ ![0, 1, 0] := by rw [Matrix.mulVec_mulVec]
          _ = ![0, 1, 0] := by rw [so3_transpose_mul, Matrix.one_mulVec]
      apply Prod.ext
      · dsimp only; rw [← Matrix.mulVec_mulVec, hx1]; exact frameMat_mulVec_e0 y.1.1 y.1.2
      · dsimp only; rw [← Matrix.mulVec_mulVec, hx2]; exact frameMat_mulVec_e1 y.1.1 y.1.2
    · intro A hA
      have h1 : (A * Fx).1 = Fy.1 := by
        rw [so3_eq_frameMat (A * Fx)]
        have hp : (A * Fx).1 *ᵥ ![1, 0, 0] = y.1.1 := by
          change (A.1 * Fx.1) *ᵥ ![1, 0, 0] = y.1.1
          rw [← Matrix.mulVec_mulVec, frameMat_mulVec_e0]
          exact congrArg (fun z : UnitTangentS2 => z.1.1) hA
        have hv : (A * Fx).1 *ᵥ ![0, 1, 0] = y.1.2 := by
          change (A.1 * Fx.1) *ᵥ ![0, 1, 0] = y.1.2
          rw [← Matrix.mulVec_mulVec, frameMat_mulVec_e1]
          exact congrArg (fun z : UnitTangentS2 => z.1.2) hA
        rw [hp, hv]
      apply Subtype.ext
      calc
        A.1 = A.1 * 1 := (Matrix.mul_one _).symm
        _ = A.1 * (Fx.1 * Fx.1ᵀ) := by rw [so3_mul_transpose]
        _ = (A * Fx).1 * Fx.1ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = Fy.1 * Fx.1ᵀ := by rw [h1]
  · -- Homeomorphism SO(3) ≃ₜ UnitTangentS2 via A ↦ so3Act A basePt
    refine ⟨{
      toFun := fun A => so3Act A basePt
      invFun := fun x => ⟨frameMat x.1.1 x.1.2, frameMat_mem_so3 x⟩
      left_inv := fun A => by
        apply Subtype.ext
        exact (so3_eq_frameMat A).symm
      right_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · exact frameMat_mulVec_e0 x.1.1 x.1.2
        · exact frameMat_mulVec_e1 x.1.1 x.1.2
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_subtype_val.matrix_mulVec continuous_const
        · exact continuous_subtype_val.matrix_mulVec continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
        have hu : ∀ k : Fin 3, Continuous (fun x : UnitTangentS2 => x.1.1 k) := fun k =>
          (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)
        have hv : ∀ k : Fin 3, Continuous (fun x : UnitTangentS2 => x.1.2 k) := fun k =>
          (continuous_apply k).comp (continuous_snd.comp continuous_subtype_val)
        fin_cases j
        · exact hu i
        · exact hv i
        · fin_cases i
          · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
          · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
          · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0)) }⟩
