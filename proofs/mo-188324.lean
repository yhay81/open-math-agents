import OMAStatements.S_mo_188324
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_188324.main := by
  intro G _ X _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨{
      toFun := fun f ↦ f 1
      invFun := fun x ↦ ⟨fun g ↦ g • x, fun g h ↦ mul_smul g h x⟩
      left_inv := fun f ↦ by
        ext g
        change g • f 1 = f g
        rw [← f.map_smul, smul_eq_mul, mul_one]
      right_inv := fun x ↦ one_smul G x }, fun _ ↦ rfl⟩, fun φ f ↦ rfl⟩
  · intro x
    exact ⟨MulAction.orbitEquivQuotientStabilizer G x |>.symm⟩
  · intro _ x
    exact Set.finite_range (fun g : G ↦ g • x)
  · exact ⟨id, id, fun _ ↦ rfl⟩
  · rintro Y Z ⟨s1, r1, h1⟩ ⟨s2, r2, h2⟩
    exact ⟨s2 ∘ s1, r1 ∘ r2, fun a ↦ by dsimp only [Function.comp_apply]; rw [h2, h1]⟩
  · rintro Y ⟨s, r, hsr⟩ hfin
    have hinj : Function.Injective s := Function.LeftInverse.injective hsr
    exact Finite.of_injective s hinj
