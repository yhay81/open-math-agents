import OMAStatements.S_mo_424149
import Mathlib

namespace OMA.P_mo_424149

open OMA.S_mo_424149

end OMA.P_mo_424149

open OMA.P_mo_424149 OMA.S_mo_424149 in
theorem OMA.solution : type_of% @OMA.S_mo_424149.main := by
  intro k _ z s t D ℓ
  refine ⟨⟨?_, by simp [DualNumber.eps_pow_two]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hs : (DualNumber.eps (R := k)).snd = (0 : DualNumber k).snd := congr_arg TrivSqZeroExt.snd h
    exact one_ne_zero hs
  · constructor
    · rintro ⟨u, hu⟩
      intro hf
      have h1 : (u.val * u.inv).fst = 1 := by simp
      rw [hu, TrivSqZeroExt.fst_mul, hf, zero_mul] at h1
      exact zero_ne_one h1
    · intro hne
      refine ⟨⟨z, (z.fst⁻¹, -z.snd * (z.fst⁻¹ * z.fst⁻¹)), ?_, ?_⟩, rfl⟩
      · apply TrivSqZeroExt.ext
        · change z.fst * z.fst⁻¹ = 1; exact mul_inv_cancel₀ hne
        · change z.fst * (-z.snd * (z.fst⁻¹ * z.fst⁻¹)) + z.snd * z.fst⁻¹ = 0
          field_simp [hne]; ring
      · apply TrivSqZeroExt.ext
        · change z.fst⁻¹ * z.fst = 1; exact inv_mul_cancel₀ hne
        · change z.fst⁻¹ * z.snd + (-z.snd * (z.fst⁻¹ * z.fst⁻¹)) * z.fst = 0
          field_simp [hne]; ring
  · have he : DualNumber k ≃ₗ[k] k × k :=
      { toFun := fun w => (w.fst, w.snd)
        invFun := fun p => (p.1, p.2)
        left_inv := fun w => rfl
        right_inv := fun p => rfl
        map_add' := fun w₁ w₂ => rfl
        map_smul' := fun c w => rfl }
    rw [he.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · refine ⟨by apply TrivSqZeroExt.ext <;> rfl, ?_⟩
    apply TrivSqZeroExt.ext
    · change (1 : k) = 1 * 1; ring
    · change s + t = 1 * t + s * 1; ring
  · constructor
    · intro h a b
      have hs := congr_arg TrivSqZeroExt.snd (h a b)
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hs
      rw [hs]; ring
    · intro h a b
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.fst_mul, add_zero]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, zero_add, add_zero, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        rw [h a b]; ring
  · intro hne
    have hdom : Module.finrank k (Fin 20 → k) = 20 := Module.finrank_fin_fun k
    refine ⟨?_, hdom⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    have hrange_pos : 0 < Module.finrank k (LinearMap.range ℓ) := by
      have hex : ∃ v, ℓ v ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
      rcases hex with ⟨v, hv⟩
      have hnt : Nontrivial (LinearMap.range ℓ) := ⟨⟨⟨ℓ v, v, rfl⟩, 0, fun h0 => hv (congr_arg Subtype.val h0)⟩⟩
      exact Module.finrank_pos
    have hrange_le : Module.finrank k (LinearMap.range ℓ) ≤ 1 := by
      calc Module.finrank k (LinearMap.range ℓ) ≤ Module.finrank k k := Submodule.finrank_le _
        _ = 1 := Module.finrank_self k
    omega
