import OMAStatements.S_mo_397360
import Mathlib.Tactic.Abel

open OMA.S_mo_397360

theorem OMA.solution : type_of% @OMA.S_mo_397360.main := by
  refine ⟨?_, ?_⟩
  · intro A V _ _ _ K
    have hanti : ∀ X Y, torsion K X Y = -torsion K Y X := by
      intro X Y
      simp only [torsion, K.br_antisymm X Y]
      abel
    have hright : ∀ (f : A) X Y, torsion K X (f • Y) = f • torsion K X Y := by
      intro f X Y
      simp only [torsion, K.nabla_smul_right, K.nabla_smul_left, K.br_smul_right, smul_sub]
      abel
    have hleft : ∀ (f : A) X Y, torsion K (f • X) Y = f • torsion K X Y := by
      intro f X Y
      rw [hanti (f • X) Y, hright f Y X, ← smul_neg, ← hanti X Y]
    refine ⟨hanti, hleft, hright, ?_, ?_⟩
    · intro X Y h1 h2
      simp only [torsion, h1, h2]
      abel
    · intro X Y hbr h1 h2
      simp only [torsion, hbr, h1, h2]
      abel
  · intro n Γ
    constructor
    · intro h
      refine ⟨Γ, fun i j k => sub_eq_zero.1 (h i j k), fun i j k => sub_self _⟩
    · rintro ⟨Q, hQsymm, hQeq⟩ i j k
      have h1 : Γ i j k = Q i j k := sub_eq_zero.1 (hQeq i j k)
      have h2 : Γ j i k = Q j i k := sub_eq_zero.1 (hQeq j i k)
      rw [h1, h2, hQsymm i j k, sub_self]
