import OMAStatements.S_mo_260174
import Mathlib

namespace OMA.P_mo_260174

open OMA.S_mo_260174

end OMA.P_mo_260174

open OMA.P_mo_260174 OMA.S_mo_260174 in
theorem OMA.solution : type_of% @OMA.S_mo_260174.main := by
  have hswap : ∀ p : ℚ × ℚ, swapAlg p = (p.2, p.1) := fun _ => rfl
  have hptr : ∀ p : ℚ × ℚ, prodTr p = p.1 + p.2 := fun _ => rfl
  have hpar : ∀ z : DualNumber ℚ, parityFlip z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (-z.snd) :=
    fun z => TrivSqZeroExt.ext (by change z.fst = z.fst + 0; ring) (by change -z.snd = 0 + -z.snd; ring)
  have hdtr : ∀ z : DualNumber ℚ, dualTr z = z.snd := fun _ => rfl
  have heps_f : (DualNumber.eps (R := ℚ)).fst = 0 := rfl
  have heps_s : (DualNumber.eps (R := ℚ)).snd = 1 := rfl
  have hpar_one : parityFlip 1 = 1 := map_one parityFlip
  have hpar_eps : parityFlip DualNumber.eps = -DualNumber.eps :=
    TrivSqZeroExt.ext (by change (0 : ℚ) = -0; ring) (by change (-1 : ℚ) = -1; rfl)
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, fun a => ⟨by rw [hswap, hptr, hptr]; ring, by rw [hptr]; norm_num⟩⟩
  · exact {
      dual_basis := fun a => by simp
      phi_invol := fun _ => rfl
      tr_phi := fun _ => rfl
      phi_theta := rfl
      phi_mul_theta := fun _ => rfl
      crosscap_sq := by simp }
  · exact {
      dual_basis := fun a => by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hptr]
        ext <;> simp
      phi_invol := fun _ => rfl
      tr_phi := fun a => by rw [hswap, hptr, hptr]; ring
      phi_theta := rfl
      phi_mul_theta := fun a => by rw [hswap]; exact Prod.ext (by simp) (by simp)
      crosscap_sq := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hswap]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
          Prod.pow_fst, Prod.pow_snd] <;> norm_num }
  · intro h
    rw [hswap] at h
    exact zero_ne_one (congr_arg Prod.fst h)
  · intro a
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdtr]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_smul,
        heps_f, TrivSqZeroExt.fst_one, mul_one, TrivSqZeroExt.snd_mul, heps_f, heps_s]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
    · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_smul,
        heps_s, TrivSqZeroExt.snd_one, mul_one]
      simp only [smul_eq_mul]; ring
  · intro a
    rw [hpar, hpar]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]; ring
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpar_one, hpar_eps,
      one_mul, mul_one, neg_add_cancel]
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
    rw [← two_smul ℚ (DualNumber.eps (R := ℚ))]
