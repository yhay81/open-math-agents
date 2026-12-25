import OMAStatements.S_mo_124552
import Mathlib

open OMA.S_mo_124552 Matrix

private lemma frob_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ trace (Mᵀ * M) := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_nonneg fun i _ => mul_self_nonneg (M i j)

private lemma frob_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    trace (Mᵀ * M) = 0 ↔ M = 0 := by
  constructor
  · intro h0
    rw [Matrix.trace] at h0
    have hcols : ∀ j : Fin n, ∑ i : Fin m, M i j * M i j = 0 := by
      have h0' : ∑ j : Fin n, ∑ i : Fin m, M i j * M i j = 0 := by
        simpa [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] using h0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun (j : Fin n) _ =>
        Finset.sum_nonneg fun (i : Fin m) _ => mul_self_nonneg (M i j)).mp h0'
      intro j; exact hall j (Finset.mem_univ j)
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_self_nonneg (M i j))).mp (hcols j) i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hij
  · rintro rfl; simp

private lemma frob_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    trace ((-M)ᵀ * (-M)) = trace (Mᵀ * M) := by
  simp

private lemma frob_mul_right_orth {m n k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (hV : Vᵀ * V = 1) :
    trace ((M * Vᵀ)ᵀ * (M * Vᵀ)) = trace (Mᵀ * M) := by
  calc trace ((M * Vᵀ)ᵀ * (M * Vᵀ))
      = trace (V * (Mᵀ * M * Vᵀ)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = trace ((Mᵀ * M * Vᵀ) * V) := Matrix.trace_mul_comm _ _
    _ = trace (Mᵀ * M * (Vᵀ * V)) := by rw [Matrix.mul_assoc]
    _ = trace (Mᵀ * M) := by rw [hV, Matrix.mul_one]

private lemma frob_proj_le {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (hPt : Pᵀ = P) (hP2 : P * P = P) :
    trace (((1 - P) * M)ᵀ * ((1 - P) * M)) ≤ trace (Mᵀ * M) := by
  have hQ_eq : ((1 - P) * M)ᵀ * ((1 - P) * M) = Mᵀ * M - Mᵀ * P * M := by
    calc ((1 - P) * M)ᵀ * ((1 - P) * M)
        = Mᵀ * (1 - P)ᵀ * ((1 - P) * M) := by rw [Matrix.transpose_mul]
      _ = Mᵀ * ((1 - P) * (1 - P)) * M := by
          simp only [Matrix.transpose_sub, Matrix.transpose_one, hPt, Matrix.mul_assoc]
      _ = Mᵀ * (1 - P) * M := by
          have : (1 - P) * (1 - P) = 1 - P := by
            simp only [mul_sub, sub_mul, one_mul, mul_one, hP2]; abel
          rw [this]
      _ = Mᵀ * M - Mᵀ * P * M := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hP_eq : (P * M)ᵀ * (P * M) = Mᵀ * P * M := by
    calc (P * M)ᵀ * (P * M)
        = Mᵀ * Pᵀ * (P * M) := by rw [Matrix.transpose_mul]
      _ = Mᵀ * (P * P) * M := by simp only [hPt, Matrix.mul_assoc]
      _ = Mᵀ * P * M := by rw [hP2]
  rw [hQ_eq, Matrix.trace_sub, ← hP_eq]
  linarith [frob_nonneg (P * M)]

theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n k r l A V1 V2 Om W P hV1 hV2 hV21 hsplit hW hPt hP2 hPOm
  intro F
  let Q : Matrix (Fin m) (Fin m) ℝ := 1 - P
  have hQ_Om : Q * (A * Om) = 0 := by
    dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hPOm, sub_self]
  have hQ_sum : Q * (A * V1) = -(Q * (A * V2 * (V2ᵀ * Om) * W)) := by
    have hOm_split : A * Om = A * V1 * (V1ᵀ * Om) + A * V2 * (V2ᵀ * Om) := by
      have h1 : A * (V1 * V1ᵀ + V2 * V2ᵀ) * Om = A * Om := by
        rw [hsplit, Matrix.mul_one]
      rw [← h1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hmulW : A * Om * W = A * V1 + A * V2 * (V2ᵀ * Om) * W := by
      rw [hOm_split, Matrix.add_mul, Matrix.mul_assoc (A * V1), hW, Matrix.mul_one]
    have h0 : Q * (A * V1 + A * V2 * (V2ᵀ * Om) * W) = 0 := by
      rw [← hmulW, ← Matrix.mul_assoc, hQ_Om, Matrix.zero_mul]
    rw [Matrix.mul_add] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hF_split : trace ((Q * A)ᵀ * (Q * A)) =
      trace ((Q * (A * V1))ᵀ * (Q * (A * V1))) + trace ((Q * (A * V2))ᵀ * (Q * (A * V2))) := by
    have hcomm : trace ((Q * A)ᵀ * (Q * A)) = trace ((Q * A) * (Q * A)ᵀ) :=
      Matrix.trace_mul_comm _ _
    rw [hcomm]
    have h1 : trace ((Q * A) * (Q * A)ᵀ) =
        trace ((Q * A * V1) * (Q * A * V1)ᵀ) + trace ((Q * A * V2) * (Q * A * V2)ᵀ) := by
      rw [← Matrix.trace_add]
      congr 1
      have hbase : Q * A * (V1 * V1ᵀ + V2 * V2ᵀ) * (Q * A)ᵀ = (Q * A) * (Q * A)ᵀ := by
        rw [hsplit, Matrix.mul_one]
      rw [← hbase]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (Q * A * V1), Matrix.trace_mul_comm (Q * A * V2)]
    simp only [Matrix.mul_assoc]
  have hbound : F (Q * A) ≤
      trace ((A * V2)ᵀ * (A * V2)) +
      trace ((A * V2 * (V2ᵀ * Om) * W)ᵀ * (A * V2 * (V2ᵀ * Om) * W)) := by
    dsimp only [F]
    rw [hF_split, hQ_sum, frob_neg]
    linarith [frob_proj_le P (A * V2) hPt hP2,
      frob_proj_le P (A * V2 * (V2ᵀ * Om) * W) hPt hP2]
  have hmid1 : F (A * V2 * V2ᵀ) = trace ((A * V2)ᵀ * (A * V2)) :=
    frob_mul_right_orth (A * V2) V2 hV2
  have hmid2 : F (A * V2 * (V2ᵀ * Om) * W * V1ᵀ) =
      trace ((A * V2 * (V2ᵀ * Om) * W)ᵀ * (A * V2 * (V2ᵀ * Om) * W)) :=
    frob_mul_right_orth (A * V2 * (V2ᵀ * Om) * W) V1 hV1
  refine ⟨by rw [hmid1, hmid2]; exact hbound, hmid1, hmid2, ?_⟩
  intro hA2
  have hF0 : F (Q * A) ≤ 0 := by
    have := hbound
    rw [hA2] at this
    simpa [F] using this
  have hFeq : F (Q * A) = 0 := le_antisymm hF0 (frob_nonneg (Q * A))
  have hQA0 : Q * A = 0 := (frob_eq_zero_iff (Q * A)).mp hFeq
  dsimp only [Q] at hQA0
  rw [Matrix.sub_mul, Matrix.one_mul] at hQA0
  exact (sub_eq_zero.mp hQA0).symm
