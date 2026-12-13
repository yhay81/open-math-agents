import OMAStatements.S_mo_424624
import Mathlib.GroupTheory.QuotientGroup.Basic

theorem OMA.solution : type_of% @OMA.S_mo_424624.main := by
  intro N A _ _ T hN hcomm
  let conjT (x : N) (t : T) : T :=
    ⟨x⁻¹ * t.1 * x, by simpa only [inv_inv] using hN.conj_mem t.1 t.2 x⁻¹⟩
  let actRep (x : N) (ξ : T →* A) : T →* A := {
    toFun := fun t => ξ (conjT x t)
    map_one' := by
      have h1 : conjT x 1 = 1 := by
        apply Subtype.ext
        change x⁻¹ * (1 : N) * x = 1
        simp
      rw [h1, map_one]
    map_mul' := fun s t => by
      have hm : conjT x (s * t) = conjT x s * conjT x t := by
        apply Subtype.ext
        change x⁻¹ * (s.1 * t.1) * x = (x⁻¹ * s.1 * x) * (x⁻¹ * t.1 * x)
        simp [mul_assoc]
      rw [hm, map_mul]
  }
  have hwd : ∀ x₁ x₂ : N, QuotientGroup.leftRel T x₁ x₂ →
      ∀ ξ : T →* A, actRep x₁ ξ = actRep x₂ ξ := by
    intro x₁ x₂ hrel ξ
    rw [QuotientGroup.leftRel_apply] at hrel
    let t₀ : T := ⟨x₁⁻¹ * x₂, hrel⟩
    have hx₂ : x₂ = x₁ * t₀.1 := by
      change x₂ = x₁ * (x₁⁻¹ * x₂)
      simp [mul_assoc]
    ext t
    change ξ (conjT x₁ t) = ξ (conjT x₂ t)
    congr 1
    have hconj : conjT x₂ t = t₀⁻¹ * conjT x₁ t * t₀ := by
      apply Subtype.ext
      change x₂⁻¹ * t.1 * x₂ = t₀.1⁻¹ * (x₁⁻¹ * t.1 * x₁) * t₀.1
      rw [hx₂, mul_inv_rev]
      simp [mul_assoc]
    rw [hconj, hcomm t₀⁻¹ (conjT x₁ t), mul_assoc, inv_mul_cancel, mul_one]
  let act (w : N ⧸ T) (ξ : T →* A) : T →* A :=
    Quotient.liftOn' w (fun x => actRep x ξ) (fun x₁ x₂ h => hwd x₁ x₂ h ξ)
  let inst : MulAction (N ⧸ T) (T →* A) := {
    smul := act
    one_smul := fun ξ => by
      change act (QuotientGroup.mk 1) ξ = ξ
      ext t
      change ξ (conjT 1 t) = ξ t
      congr 1
      apply Subtype.ext
      change (1 : N)⁻¹ * t.1 * 1 = t.1
      simp
    mul_smul := fun w₁ w₂ ξ => by
      refine QuotientGroup.induction_on w₁ fun x₁ => ?_
      refine QuotientGroup.induction_on w₂ fun x₂ => ?_
      ext t
      change ξ (conjT (x₁ * x₂) t) = ξ (conjT x₂ (conjT x₁ t))
      congr 1
      apply Subtype.ext
      change (x₁ * x₂)⁻¹ * t.1 * (x₁ * x₂) = x₂⁻¹ * (x₁⁻¹ * t.1 * x₁) * x₂
      rw [mul_inv_rev]
      simp [mul_assoc]
  }
  exact ⟨inst, fun _ _ _ => rfl⟩
