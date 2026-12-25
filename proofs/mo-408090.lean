import OMAStatements.S_mo_408090
import Mathlib

open OMA.S_mo_408090 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_408090.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ D _ _ ι F _
    refine ⟨fun X Y i => (F i).map_zero X Y, fun X Y f g hf hg => ⟨fun i => ?_, fun i => ?_⟩,
      fun W X Y Z a f b hf i => ?_⟩
    · rw [(F i).map_add, hf i, hg i, add_zero]
    · rw [(F i).map_neg, hf i, neg_zero]
    · simp [(F i).map_comp, hf i]
  · intro C _ D _ _ ι _ F X Y f
    exact ⟨fun h => h default, fun h i => by rw [Unique.eq_default i]; exact h⟩
  · intro C₀ C _ _ D _ _ ι F₀ F Ind hcomm X Y f hf i
    exact hcomm i X Y f hf
  · intro G _ H X _
    refine ⟨{
      toFun := fun ⟨φ, hφ⟩ =>
        ⟨φ (QuotientGroup.mk 1), fun ⟨h, hh⟩ => by
          have heq := hφ h (QuotientGroup.mk 1)
          have hmk : h • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := by
            change QuotientGroup.mk (h * 1) = QuotientGroup.mk 1
            rw [mul_one]
            exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hh)
          rw [hmk] at heq
          exact heq.symm⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨Quotient.lift (fun g : G => g • x) (fun g1 g2 hrel => by
            have hmem : g1⁻¹ * g2 ∈ H := QuotientGroup.leftRel_apply.mp hrel
            have hfix : (g1⁻¹ * g2) • x = x := hx ⟨g1⁻¹ * g2, hmem⟩
            calc g1 • x = g1 • ((g1⁻¹ * g2) • x) := by rw [hfix]
              _ = g2 • x := by rw [← mul_smul]; simp),
         fun g q => by
            refine Quotient.inductionOn' q fun g0 => ?_
            change (g * g0) • x = g • (g0 • x)
            exact mul_smul g g0 x⟩
      left_inv := fun ⟨φ, hφ⟩ => by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn' q fun g => ?_
        change g • φ (QuotientGroup.mk 1) = φ (QuotientGroup.mk g)
        have h := hφ g (QuotientGroup.mk 1)
        have hmk : g • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk g := by
          change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
          rw [mul_one]
        rw [hmk] at h
        exact h.symm
      right_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext
        exact one_smul G x
    }⟩
