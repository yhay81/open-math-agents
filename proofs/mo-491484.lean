import OMAStatements.S_mo_491484
import Mathlib

open OMA.S_mo_491484

theorem OMA.solution : type_of% @OMA.S_mo_491484.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ ι _ _ e hidem horth hsum V _ _ v
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc v = (1 : R) • v := (one_smul R v).symm
        _ = (∑ i : ι, e i) • v := by rw [hsum]
        _ = ∑ i : ι, e i • v := Finset.sum_smul
    · intro i; rw [smul_smul, hidem i]
    · intro i j hij; rw [smul_smul, horth i j hij, zero_smul]
    · intro w hw hsw i
      calc w i = e i • w i := (hw i).symm
        _ = ∑ j : ι, e i • w j := by
              rw [Finset.sum_eq_single i]
              · intro j _ hji
                rw [← hw j, smul_smul, horth i j hji.symm, zero_smul]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = e i • ∑ j : ι, w j := (Finset.smul_sum).symm
        _ = e i • v := by rw [hsw]
  · intro K _
    refine ⟨?_, ?_, fun c => ⟨Polynomial.C c, Polynomial.eval_C⟩⟩
    · ext p
      simp only [LinearMap.mem_ker, mulX, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
        Submodule.mem_bot]
      exact (mul_eq_zero.trans ⟨fun h => h.resolve_left Polynomial.X_ne_zero, Or.inr⟩)
    · intro p
      simp only [LinearMap.mem_range, mulX, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      constructor
      · intro hp
        have h0 : p.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
        refine ⟨p.divX, ?_⟩
        have hx := Polynomial.X_mul_divX_add p
        rwa [h0, map_zero, add_zero] at hx
      · rintro ⟨q, rfl⟩
        simp
  · intro K _
    refine ⟨?_, ?_, fun c => ⟨TrivSqZeroExt.inl c, rfl⟩, ?_⟩
    · ext p
      simp only [LinearMap.mem_ker, LinearMap.mem_range, mulEps, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul]
      constructor
      · intro hp
        have hf : p.fst = 0 := by
          have := congrArg TrivSqZeroExt.snd hp
          simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
            MulOpposite.unop_op, zero_mul, one_mul, zero_add] at this
          exact this
        refine ⟨TrivSqZeroExt.inl p.snd, ?_⟩
        apply TrivSqZeroExt.ext
        · simp [hf]
        · simp
      · rintro ⟨q, rfl⟩
        apply TrivSqZeroExt.ext
        · simp
        · simp
    · intro p
      simp only [LinearMap.mem_range, mulEps, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      constructor
      · intro hp
        refine ⟨TrivSqZeroExt.inl p.snd, ?_⟩
        apply TrivSqZeroExt.ext
        · simp [hp]
        · simp
      · rintro ⟨q, rfl⟩
        simp
    · rintro ⟨s, hlin, hs⟩
      have hsm := hlin (TrivSqZeroExt.inr (1 : K)) (1 : K)
      have hzero : (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K).fst * (1 : K) = 0 := by simp
      rw [hzero, map_zero] at hsm
      have hsnd := congrArg TrivSqZeroExt.snd hsm
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, zero_mul, one_mul, zero_add, hs 1] at hsnd
      exact zero_ne_one hsnd
