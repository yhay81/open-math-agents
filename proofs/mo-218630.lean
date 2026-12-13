import OMAStatements.S_mo_218630

open OMA.S_mo_218630

theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have hone : ∀ x : Conf M k, permAct 1 x = x := by
    intro x
    ext i
    rfl
  have hmul : ∀ (σ τ : Equiv.Perm (Fin k)) (x : Conf M k),
      permAct (σ * τ) x = permAct σ (permAct τ x) := by
    intro σ τ x
    ext i
    simp [permAct, mul_inv_rev]
  have hfree : ∀ (σ : Equiv.Perm (Fin k)) (x : Conf M k), permAct σ x = x → σ = 1 := by
    intro σ x h
    have hinv : σ⁻¹ = 1 := Equiv.ext fun i => x.2 (congrFun (congrArg Subtype.val h) i)
    simpa using congrArg Inv.inv hinv
  refine ⟨hone, hmul, hfree, fun x => ?_⟩
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin k) => permAct σ x) := by
    intro σ τ h
    dsimp only at h
    have h1 : permAct (τ⁻¹ * σ) x = x := by
      rw [hmul, h, ← hmul, inv_mul_cancel, hone]
    have h2 : τ⁻¹ * σ = 1 := hfree (τ⁻¹ * σ) x h1
    exact (eq_of_inv_mul_eq_one h2).symm
  rw [Nat.card_congr (Equiv.ofInjective _ hinj).symm, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
