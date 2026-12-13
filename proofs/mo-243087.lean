import OMAStatements.S_mo_243087
import Mathlib

open OMA.S_mo_243087 ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_243087.main := by
  intro n
  refine ⟨fun A A' C r => ⟨?_, ?_⟩, fun A C => ?_, fun A hA => ?_, fun U hU A C => ?_⟩
  · simp [B, add_mul, Matrix.trace_add]; ring
  · simp [B, Matrix.trace_smul]
  · simp [B, Matrix.trace_mul_comm A C]
  · have key : -(A * A).trace = (A * A.conjTranspose).trace := by
      rw [hA.1]; simp [Matrix.trace_neg]
    have hnn : 0 ≤ (A * A.conjTranspose).trace :=
      (Matrix.posSemidef_self_mul_conjTranspose A).trace_nonneg
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 hnn
    refine ⟨by simpa [B, key] using h1, fun h => ?_, fun h => by simp [B, h]⟩
    have h0 : (A * A.conjTranspose).trace = 0 := by
      apply Complex.ext
      · simpa [B, key] using h
      · simpa using h2.symm
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h0
  · have hU' : U.conjTranspose * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff' (A := U)).1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    have : (U * A * U.conjTranspose * (U * C * U.conjTranspose)) =
        U * (A * C) * U.conjTranspose := by
      calc U * A * U.conjTranspose * (U * C * U.conjTranspose)
          = U * A * (U.conjTranspose * U) * C * U.conjTranspose := by
            simp only [Matrix.mul_assoc]
        _ = U * (A * C) * U.conjTranspose := by
            rw [hU']; simp only [Matrix.mul_one, Matrix.mul_assoc]
    simp only [B, this]
    rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
