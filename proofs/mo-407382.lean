import OMAStatements.S_mo_407382

-- Problem: Trivialization of the extended principal G-bundle (G × G) / P (MathOverflow 407382)
-- Upstream: statements/mo-407382.lean (declaration OMA.S_mo_407382.main)
-- Credit: @yhay81

open OMA.S_mo_407382 in
theorem OMA.solution : type_of% @OMA.S_mo_407382.main := by
  intro G _ P
  let toF : ExtBundle P → (G ⧸ P) × G := fun q =>
    Quotient.liftOn q (fun a => ((a.1 : G ⧸ P), a.1 * a.2)) fun a b h => by
      rcases h with ⟨p, h1, h2⟩
      apply Prod.ext
      · rw [QuotientGroup.eq, h1, inv_mul_cancel_left]
        exact p.2
      · rw [h1, h2, mul_assoc, ← mul_assoc (p : G), mul_inv_cancel, one_mul]
  let invF : (G ⧸ P) × G → ExtBundle P := fun ⟨q, k⟩ =>
    Quotient.liftOn q (fun g => mkExt P (g, g⁻¹ * k)) fun g₁ g₂ h => by
      have hp : g₁⁻¹ * g₂ ∈ P := QuotientGroup.leftRel_apply.mp h
      apply Quotient.sound
      refine ⟨⟨g₁⁻¹ * g₂, hp⟩, ?_, ?_⟩
      · simp
      · simp [mul_assoc]
  let Φ : ExtBundle P ≃ (G ⧸ P) × G :=
    { toFun := toF
      invFun := invF
      left_inv := fun q => Quotient.inductionOn q fun ⟨g, h⟩ => by
        change mkExt P (g, g⁻¹ * (g * h)) = mkExt P (g, h)
        rw [inv_mul_cancel_left]
      right_inv := fun ⟨q, k⟩ => Quotient.inductionOn q fun g => by
        change ((g : G ⧸ P), g * (g⁻¹ * k)) = ((g : G ⧸ P), k)
        rw [mul_inv_cancel_left] }
  refine ⟨Φ, fun g h => rfl, fun q k => Quotient.inductionOn q fun ⟨g, h⟩ => ?_⟩
  change ((g : G ⧸ P), g * (h * k)) = ((g : G ⧸ P), g * h * k)
  rw [mul_assoc]
