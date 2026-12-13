import OMAStatements.S_mo_123280
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_123280.main := by
  intro C D _ _ L R₀ ε hu
  refine ⟨?_, ?_⟩
  · refine ⟨fun Y Y' g => (hu (R₀ Y) Y' (ε Y ≫ g)).choose,
      fun Y Y' g => (hu (R₀ Y) Y' (ε Y ≫ g)).choose_spec.1, ?_⟩
    intro Rm hRm
    funext Y Y' g
    exact (hu (R₀ Y) Y' (ε Y ≫ g)).choose_spec.2 _ (hRm Y Y' g)
  · have bij : ∀ X Y, Function.Bijective (fun f' : X ⟶ R₀ Y => L.map f' ≫ ε Y) := fun X Y =>
      ⟨fun a b h => (hu X Y _).unique h.symm.symm rfl |>.symm ▸ ((hu X Y _).unique rfl h.symm).symm,
        fun f => ⟨(hu X Y f).choose, (hu X Y f).choose_spec.1⟩⟩
    let e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ R₀ Y) := fun X Y => (Equiv.ofBijective _ (bij X Y)).symm
    have he : ∀ X' X Y (f : X' ⟶ X) (g : L.obj X ⟶ Y), e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
      intro X' X Y f g
      apply (bij X' Y).1
      have h1 : L.map (e X Y g) ≫ ε Y = g := Equiv.ofBijective_apply_symm_apply _ (bij X Y) g
      have h2 : L.map (e X' Y (L.map f ≫ g)) ≫ ε Y = L.map f ≫ g :=
        Equiv.ofBijective_apply_symm_apply _ (bij X' Y) _
      simp only [h2, Functor.map_comp, Category.assoc, h1]
    refine ⟨Adjunction.rightAdjointOfEquiv e he, Adjunction.adjunctionOfEquivRight e he,
      fun Y => rfl, fun Y => heq_of_eq ?_⟩
    simp [Adjunction.adjunctionOfEquivRight, e]
