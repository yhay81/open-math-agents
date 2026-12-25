import OMAStatements.S_mo_513119
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513119.main := by
  intro A _ _ r r1 r2 rW c1 c2 cW E
  have h2half : (2 : A) * OMA.S_mo_513119.half E = E := by
    unfold OMA.S_mo_513119.half
    rw [(map_ofNat (algebraMap ℚ A) 2).symm, ← mul_assoc, ← map_mul]
    rw [show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_513119.tdInv
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, smul_eq_mul, one_mul, mul_one, MulOpposite.op_one, one_smul,
        TrivSqZeroExt.snd_one]
      ring
  · unfold OMA.S_mo_513119.ch OMA.S_mo_513119.tdInv
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, smul_eq_mul, mul_one, mul_neg, MulOpposite.op_one, one_smul]
      ring
  · unfold OMA.S_mo_513119.ch OMA.S_mo_513119.tdInv
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, smul_eq_mul, mul_one, mul_neg, Nat.cast_ofNat, MulOpposite.op_one, one_smul]
      rw [h2half]
      ring
  · intro hE heq
    have hsnd := congrArg TrivSqZeroExt.snd heq
    unfold OMA.S_mo_513119.ch OMA.S_mo_513119.tdInv at hsnd
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, smul_eq_mul, mul_one, mul_neg, Nat.cast_ofNat, MulOpposite.op_one, one_smul] at hsnd
    rw [h2half] at hsnd
    have hhalf0 : OMA.S_mo_513119.half E = 0 := by linear_combination h2half - hsnd
    apply hE
    rw [← h2half, hhalf0, mul_zero]
  · unfold OMA.S_mo_513119.ch
    ext <;> simp [Nat.cast_add]
  · unfold OMA.S_mo_513119.ch
    simp
