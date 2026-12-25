import OMAStatements.S_mo_301686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301686.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E B _ _ p hB hfib hlift e₁ e₂
    obtain ⟨e₁', hp', hj1⟩ := hlift e₁ (p e₂) (hB (p e₁) (p e₂))
    exact hj1.trans (hfib e₁' e₂ hp')
  · intro A B C _ _ _ f g hexact
    refine ⟨?_, ?_⟩
    · intro hA hC
      refine ⟨fun b₁ b₂ => ?_⟩
      have hmem : b₁⁻¹ * b₂ ∈ g.ker := by
        rw [MonoidHom.mem_ker]
        exact Subsingleton.elim _ _
      rw [hexact] at hmem
      rcases hmem with ⟨a, ha⟩
      have ha1 : a = 1 := Subsingleton.elim a 1
      rw [ha1, map_one] at ha
      exact eq_of_inv_mul_eq_one ha.symm
    · intro hfinj hgsurj
      have hker : Nat.card g.ker = Nat.card A := by
        rw [hexact]
        exact (Nat.card_congr (Equiv.ofInjective f hfinj).symm)
      have hquot : Nat.card (B ⧸ g.ker) = Nat.card C := by
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).toEquiv
      have hlag : Nat.card B = Nat.card (B ⧸ g.ker) * Nat.card g.ker := by
        have := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
        exact this
      rw [hlag, hquot, hker, mul_comm]
  · intro M₀ W M₁ _ _ _ e₀ e₁
    exact ⟨e₀.trans e₁.symm⟩
