import OMAStatements.S_mo_35887
import Mathlib

open OMA.S_mo_35887

theorem OMA.solution : type_of% @OMA.S_mo_35887.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨by norm_num, by ring⟩
  · intro m x
    simp [nsmul_eq_mul]
  · intro d r Q f
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hQ
      ext i j
      cases i with
      | inl i =>
          cases j with
          | inl j =>
              have := congrFun (congrFun hQ i) j
              simpa [extendForm, Matrix.transpose_apply, Matrix.fromBlocks] using this
          | inr j => simp [extendForm, Matrix.transpose_apply, Matrix.fromBlocks]
      | inr i =>
          cases j with
          | inl j => simp [extendForm, Matrix.transpose_apply, Matrix.fromBlocks]
          | inr j =>
              by_cases hij : i = j <;>
                simp [extendForm, Matrix.transpose_apply, Matrix.fromBlocks, Matrix.diagonal, hij, eq_comm]
    · unfold extendForm
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    · intro hf v w
      subst hf
      constructor
      · simp [extendForm, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [extendForm, Matrix.fromBlocks_mulVec]
    · intro hpos
      have hp : posCount f = r := by
        unfold posCount
        rw [Finset.filter_eq_self.mpr (fun j _ => hpos j), Finset.card_fin]
      have hn : negCount f = 0 := by
        unfold negCount
        rw [Finset.filter_eq_empty_iff.mpr (fun j _ => not_lt.mpr (hpos j).le), Finset.card_empty]
      rw [hp, hn]; simp
    · intro hneg
      have hp : posCount f = 0 := by
        unfold posCount
        rw [Finset.filter_eq_empty_iff.mpr (fun j _ => not_lt.mpr (hneg j).le), Finset.card_empty]
      have hn : negCount f = r := by
        unfold negCount
        rw [Finset.filter_eq_self.mpr (fun j _ => hneg j), Finset.card_fin]
      rw [hp, hn]; simp
    · intro hf
      subst hf
      have hp : posCount (0 : Fin r → ℚ) = 0 := by
        unfold posCount
        simp
      have hn : negCount (0 : Fin r → ℚ) = 0 := by
        unfold negCount
        simp
      rw [hp, hn]; simp
  · unfold branchEuler
    norm_num
