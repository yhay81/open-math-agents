import OMAStatements.S_mo_395853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395853.main := by
  intro α β H _
  have hrange : ∀ φ : FreeGroup (α ⊕ β) →* H,
      (φ.comp (FreeGroup.map Sum.inl)).range ⊔ (φ.comp (FreeGroup.map Sum.inr)).range = φ.range := by
    intro φ
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨a, rfl⟩; exact ⟨FreeGroup.map Sum.inl a, rfl⟩
      · rintro _ ⟨b, rfl⟩; exact ⟨FreeGroup.map Sum.inr b, rfl⟩
    · rintro _ ⟨w, rfl⟩
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of x =>
        cases x with
        | inl a =>
          exact Subgroup.mem_sup_left ⟨FreeGroup.of a, by simp⟩
        | inr b =>
          exact Subgroup.mem_sup_right ⟨FreeGroup.of b, by simp⟩
      | inv_of x ih =>
        rw [map_inv]
        exact Subgroup.inv_mem _ ih
      | mul x y ihx ihy =>
        rw [map_mul]
        exact Subgroup.mul_mem _ ihx ihy
  refine ⟨?_, ?_, hrange, ?_⟩
  · refine ⟨{
      toFun := fun φ ↦ (φ.comp (FreeGroup.map Sum.inl), φ.comp (FreeGroup.map Sum.inr))
      invFun := fun p ↦ FreeGroup.lift (Sum.elim (fun a ↦ p.1 (FreeGroup.of a)) (fun b ↦ p.2 (FreeGroup.of b)))
      left_inv := fun φ ↦ by
        apply FreeGroup.ext_hom
        intro x
        cases x with
        | inl a => simp
        | inr b => simp
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply FreeGroup.ext_hom; intro a; simp
        · apply FreeGroup.ext_hom; intro b; simp }, fun φ ↦ ⟨rfl, rfl⟩⟩
  · intro _ _
    exact Fintype.card_sum
  · intro φ hsurj
    rw [hrange φ, MonoidHom.range_eq_top_of_surjective φ hsurj]
