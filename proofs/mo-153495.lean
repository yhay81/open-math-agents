import OMAStatements.S_mo_153495

namespace OMA_Helpers

lemma canonical_completion_injective (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    Function.Injective
      (fun (r : R) (n : ℕ) =>
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) := by
  intro r₁ r₂ h
  have hmem : ∀ n : ℕ, r₁ - r₂ ∈ IsLocalRing.maximalIdeal R ^ n := fun n =>
    Ideal.Quotient.eq.mp (congrFun h n)
  have hinf : r₁ - r₂ ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n :=
    Ideal.mem_iInf.mpr hmem
  have hbot : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  rw [hbot, Ideal.mem_bot] at hinf
  exact sub_eq_zero.mp hinf

lemma endomorphism_eq_id (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (φ : R →+* R)
    (hφ : ∀ (n : ℕ) (r : R),
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (φ r) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) :
    φ = RingHom.id R := by
  ext r
  exact canonical_completion_injective R (funext fun n => hφ n r)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_153495.main := by
  refine ⟨canonical_completion_injective, endomorphism_eq_id, ?_⟩
  intro R _ _ _ _ φ ψ hφ hcompat
  have hφid : φ = RingHom.id R := endomorphism_eq_id R φ hφ
  rw [hφid, RingHom.comp_id] at hcompat
  exact IsLocalization.ringHom_ext (nonZeroDivisors R) (by
    rw [hcompat, RingHom.id_comp])
