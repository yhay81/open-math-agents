import OMAStatements.S_mo_479589
import Mathlib.GroupTheory.GroupAction.Defs

theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  constructor
  · intro G X _ _
    constructor
    · intro hinj g x hgx
      have heq : (g • x, x) = ((1 : G) • x, x) := by rw [hgx, one_smul]
      exact congrArg Prod.fst (hinj (a₁ := (g, x)) (a₂ := (1, x)) heq)
    · intro hfree p₁ p₂ hp
      dsimp only at hp
      obtain ⟨hg0, hx⟩ := Prod.mk.inj hp
      have hg : p₁.1 • p₂.2 = p₂.1 • p₂.2 := by rwa [hx] at hg0
      have h1 : (p₂.1⁻¹ * p₁.1) • p₂.2 = p₂.2 := by
        rw [mul_smul, hg, inv_smul_smul]
      have hg1 : p₁.1 = p₂.1 := (inv_mul_eq_one.mp (hfree _ _ h1)).symm
      exact Prod.ext hg1 hx
  · intro G _
    constructor
    · intro hinj
      refine ⟨fun a b => ?_⟩
      exact congrArg Prod.fst (hinj (a₁ := (a, PUnit.unit)) (a₂ := (b, PUnit.unit)) rfl)
    · intro hsub p₁ p₂ _
      exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
