import OMAStatements.S_mo_345980
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Action.Defs

open OMA.S_mo_345980

private lemma balancedRel_equiv (G : Type) [Group G] (P : Subgroup G) (Y : Type) [MulAction P Y] :
    Equivalence (balancedRel G P Y) where
  refl := fun ⟨g, y⟩ => ⟨1, by simp, by simp⟩
  symm := by
    rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨p, h1, h2⟩
    refine ⟨p⁻¹, ?_, ?_⟩
    · simp [← h1]
    · simp [h2]
  trans := by
    rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨g₃, y₃⟩ ⟨p, h1, h2⟩ ⟨q, h3, h4⟩
    refine ⟨p * q, ?_, ?_⟩
    · simp [← h3, ← h1, mul_assoc]
    · simp [h2, h4, mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_345980.main := by
  intro G _ P Y _
  let hR := balancedRel_equiv G P Y
  let s : Setoid (G × Y) := Setoid.mk (balancedRel G P Y) hR
  refine ⟨hR, fun g => Quotient.lift (fun x => Quotient.mk s (g * x.1, x.2)) ?_, ?_, ?_, ?_⟩
  · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨p, h1, h2⟩
    apply Quotient.sound
    exact ⟨p, by simp [mul_assoc, h1], h2⟩
  · intro g g' y
    rfl
  · intro q
    refine Quotient.inductionOn q fun ⟨g', y⟩ => ?_
    change Quotient.mk s (1 * g', y) = Quotient.mk s (g', y)
    simp
  · intro g₁ g₂ q
    refine Quotient.inductionOn q fun ⟨g', y⟩ => ?_
    change Quotient.mk s (g₁ * g₂ * g', y) = Quotient.mk s (g₁ * (g₂ * g'), y)
    rw [mul_assoc]
