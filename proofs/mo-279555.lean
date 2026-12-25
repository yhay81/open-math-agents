import OMAStatements.S_mo_279555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h00.symm]
      · rintro ⟨a, b⟩ hM
        have ha := congrFun (congrFun hM 0) 0
        have hb := congrFun (congrFun hM 0) 1
        simp at ha hb
        exact Prod.ext ha.symm hb.symm
    · rintro ⟨⟨a, b⟩, rfl, _⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      refine ⟨v 0, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h0]
      · intro a ha
        have := congrFun ha 0; simpa using this.symm
    · rintro ⟨a, rfl, _⟩
      ext i; fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h1 := congrFun h 1
      simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1
      refine ⟨v 1, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h1]
      · intro a ha
        have := congrFun ha 1; simpa using this.symm
    · rintro ⟨a, rfl, _⟩
      ext i; fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]
