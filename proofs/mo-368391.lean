import OMAStatements.S_mo_368391
import Mathlib

namespace OMA.P_mo_368391

open OMA.S_mo_368391

end OMA.P_mo_368391

open OMA.P_mo_368391 OMA.S_mo_368391 in
theorem OMA.solution : type_of% @OMA.S_mo_368391.main := by
  intro n A v w d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hdet heq
    have h1 := congr_arg A.adjugate.mulVec heq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    funext i
    have hi := congr_fun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hdet hi
  · intro _
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  · constructor
    · intro hbij
      let e := Equiv.ofBijective A.mulVec hbij
      let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => e.symm (Pi.single j 1) i
      have hAB : A * B = 1 := by
        ext i j
        have := congr_fun (e.apply_symm_apply (Pi.single j 1)) i
        simp only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.one_apply]
        change (A.mulVec (e.symm (Pi.single j 1))) i = _
        rw [show A.mulVec (e.symm (Pi.single j 1)) = e (e.symm (Pi.single j 1)) from rfl,
          e.apply_symm_apply, Pi.single_apply]
      have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · intro hdet
      have hu : IsUnit A.det := Int.isUnit_iff.mpr hdet
      obtain ⟨u, hu_eq⟩ := hu
      let B : Matrix (Fin n) (Fin n) ℤ := (u⁻¹ : ℤˣ).val • A.adjugate
      have hAB : A * B = 1 := by
        simp only [B, Matrix.mul_smul, Matrix.mul_adjugate, ← hu_eq, smul_smul]
        rw [show (u⁻¹ : ℤˣ).val * u.val = 1 from by exact_mod_cast Units.inv_mul u, one_smul]
      have hBA : B * A = 1 := by
        simp only [B, Matrix.smul_mul, Matrix.adjugate_mul, ← hu_eq, smul_smul]
        rw [show (u⁻¹ : ℤˣ).val * u.val = 1 from by exact_mod_cast Units.inv_mul u, one_smul]
      refine ⟨fun x y hxy => ?_, fun y => ⟨B.mulVec y, ?_⟩⟩
      · have h := congr_arg B.mulVec hxy
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.one_mulVec] at h
        exact h
      · rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  · intro hd
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have : NeZero d.natAbs := ⟨Nat.ne_of_gt hpos⟩
    rw [Nat.card_eq_fintype_card, ZMod.card]
  · intro hn
    have h := add_pow (-1 : ℤ) (1 : ℤ) n
    rw [neg_add_cancel, zero_pow (by omega : n ≠ 0)] at h
    convert h.symm using 1
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
