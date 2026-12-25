import OMAStatements.S_mo_55347
import Mathlib

open OMA.S_mo_55347

private lemma comm_brandt2 (C : Matrix (Fin 2) (Fin 2) ℤ) (h : C * brandt2 = brandt2 * C) :
    ∃ a k : ℤ, C = !![a, 2 * k; 3 * k, a - k] := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  simp only [brandt2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
  refine ⟨C 0 0, C 0 0 - C 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

private lemma comm_brandt2_T (C : Matrix (Fin 2) (Fin 2) ℤ)
    (h : C * brandt2.transpose = brandt2.transpose * C) :
    ∃ a k : ℤ, C = !![a, 3 * k; 2 * k, a - k] := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  simp only [brandt2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
  refine ⟨C 0 0, C 0 0 - C 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_55347.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- RationallyCyclic brandt2
    refine ⟨![0, 1], fun w => ⟨2, by norm_num, !![w 0 + 2 * w 1, 2 * w 0; 3 * w 0, 2 * w 1], ?_, ?_⟩⟩
    · have heq : (!![w 0 + 2 * w 1, 2 * w 0; 3 * w 0, 2 * w 1] : Matrix (Fin 2) (Fin 2) ℤ) =
          w 0 • brandt2 + (2 * w 1) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.transpose_apply, brandt2, Fin.isValue]; simp [zsmul_eq_mul]; try ring)
      rw [heq]
      let S := Subring.closure ({brandt2} : Set (Matrix (Fin 2) (Fin 2) ℤ))
      have hB : brandt2 ∈ S := Subring.subset_closure (Set.mem_singleton _)
      exact S.add_mem (S.zsmul_mem hB (w 0)) (S.zsmul_mem S.one_mem (2 * w 1))
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · -- NeverCyclic brandt2
    intro T hB hcomm ⟨v, hv⟩
    obtain ⟨C1, hC1T, hC1⟩ := hv ![1, 0]
    obtain ⟨C2, hC2T, hC2⟩ := hv ![0, 1]
    obtain ⟨a1, k1, rfl⟩ := comm_brandt2 C1 (hcomm C1 hC1T brandt2 hB)
    obtain ⟨a2, k2, rfl⟩ := comm_brandt2 C2 (hcomm C2 hC2T brandt2 hB)
    have e10 := congrFun hC1 0
    have e11 := congrFun hC1 1
    have e20 := congrFun hC2 0
    have e21 := congrFun hC2 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e10 e11 e20 e21
    let x := v 0
    let y := v 1
    have hdet : (a1 * k2 - a2 * k1) * ((x - y) * (3 * x + 2 * y)) = 1 := by
      have : (a1 * k2 - a2 * k1) * (3 * x * x - x * y - 2 * y * y) =
          (a1 * x + 2 * k1 * y) * (3 * k2 * x + (a2 - k2) * y) -
          (a2 * x + 2 * k2 * y) * (3 * k1 * x + (a1 - k1) * y) := by ring
      rw [show (x - y) * (3 * x + 2 * y) = 3 * x * x - x * y - 2 * y * y by ring, this]
      change (a1 * v 0 + 2 * k1 * v 1) * (3 * k2 * v 0 + (a2 - k2) * v 1) -
        (a2 * v 0 + 2 * k2 * v 1) * (3 * k1 * v 0 + (a1 - k1) * v 1) = 1
      rw [e10, e11, e20, e21]; norm_num
    have hu1 : x - y = 1 ∨ x - y = -1 := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr
      ⟨(a1 * k2 - a2 * k1) * (3 * x + 2 * y), by linarith⟩)
    have hu2 : 3 * x + 2 * y = 1 ∨ 3 * x + 2 * y = -1 := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr
      ⟨(a1 * k2 - a2 * k1) * (x - y), by linarith⟩)
    rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> omega
  · -- RationallyCyclic brandt2.transpose
    refine ⟨![0, 1], fun w => ⟨3, by norm_num, !![w 0 + 3 * w 1, 3 * w 0; 2 * w 0, 3 * w 1], ?_, ?_⟩⟩
    · have heq : (!![w 0 + 3 * w 1, 3 * w 0; 2 * w 0, 3 * w 1] : Matrix (Fin 2) (Fin 2) ℤ) =
          w 0 • brandt2.transpose + (3 * w 1) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.transpose_apply, brandt2, Fin.isValue]; simp [zsmul_eq_mul]; try ring)
      rw [heq]
      let S := Subring.closure ({brandt2.transpose} : Set (Matrix (Fin 2) (Fin 2) ℤ))
      have hB : brandt2.transpose ∈ S := Subring.subset_closure (Set.mem_singleton _)
      exact S.add_mem (S.zsmul_mem hB (w 0)) (S.zsmul_mem S.one_mem (3 * w 1))
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · -- NeverCyclic brandt2.transpose
    intro T hB hcomm ⟨v, hv⟩
    obtain ⟨C1, hC1T, hC1⟩ := hv ![1, 0]
    obtain ⟨C2, hC2T, hC2⟩ := hv ![0, 1]
    obtain ⟨a1, k1, rfl⟩ := comm_brandt2_T C1 (hcomm C1 hC1T brandt2.transpose hB)
    obtain ⟨a2, k2, rfl⟩ := comm_brandt2_T C2 (hcomm C2 hC2T brandt2.transpose hB)
    have e10 := congrFun hC1 0
    have e11 := congrFun hC1 1
    have e20 := congrFun hC2 0
    have e21 := congrFun hC2 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e10 e11 e20 e21
    let x := v 0
    let y := v 1
    have hdet : (a1 * k2 - a2 * k1) * ((x + y) * (2 * x - 3 * y)) = 1 := by
      have : (a1 * k2 - a2 * k1) * (2 * x * x - x * y - 3 * y * y) =
          (a1 * x + 3 * k1 * y) * (2 * k2 * x + (a2 - k2) * y) -
          (a2 * x + 3 * k2 * y) * (2 * k1 * x + (a1 - k1) * y) := by ring
      rw [show (x + y) * (2 * x - 3 * y) = 2 * x * x - x * y - 3 * y * y by ring, this]
      change (a1 * v 0 + 3 * k1 * v 1) * (2 * k2 * v 0 + (a2 - k2) * v 1) -
        (a2 * v 0 + 3 * k2 * v 1) * (2 * k1 * v 0 + (a1 - k1) * v 1) = 1
      rw [e10, e11, e20, e21]; norm_num
    have hu1 : x + y = 1 ∨ x + y = -1 := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr
      ⟨(a1 * k2 - a2 * k1) * (2 * x - 3 * y), by linarith⟩)
    have hu2 : 2 * x - 3 * y = 1 ∨ 2 * x - 3 * y = -1 := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr
      ⟨(a1 * k2 - a2 * k1) * (x + y), by linarith⟩)
    rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> omega
