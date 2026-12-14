import OMAStatements.S_mo_429107

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G := {
    carrier := {σ : G | ∀ b : B, σ • b ∈ n ↔ b ∈ n}
    one_mem' := fun b => by simp
    mul_mem' := fun {σ τ} hσ hτ b => by
      rw [mul_smul, hσ, hτ]
    inv_mem' := fun {σ} hσ b => by
      have h := (hσ (σ⁻¹ • b)).symm
      rwa [smul_inv_smul] at h
  }
  let S : Subring B := {
    carrier := {b : B | ∀ σ ∈ D, σ • b = b}
    one_mem' := fun σ _ => smul_one σ
    mul_mem' := fun {a b} ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ]
    zero_mem' := fun σ _ => smul_zero σ
    add_mem' := fun {a b} ha hb σ hσ => by rw [smul_add, ha σ hσ, hb σ hσ]
    neg_mem' := fun {a} ha σ hσ => by rw [smul_neg, ha σ hσ]
  }
  exact ⟨D, S, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
