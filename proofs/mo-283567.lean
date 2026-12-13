import OMAStatements.S_mo_283567

open Set
open OMA.S_mo_283567

namespace OMA_Helpers

section ExtensionById

private lemma continuous_of_closed_cover {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ)
    {F : Y → Z} (hFA : Continuous fun a : A => F a.1)
    (hFB : Continuous fun b : B => F b.1) : Continuous F := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hEq : F ⁻¹' C =
      (Subtype.val '' ((fun a : A => F a.1) ⁻¹' C)) ∪
      (Subtype.val '' ((fun b : B => F b.1) ⁻¹' C)) := by
    ext y
    constructor
    · intro hy
      have hAB : y ∈ A ∨ y ∈ B := by
        have : y ∈ A ∪ B := hcov.symm ▸ mem_univ y
        exact this
      rcases hAB with hyA | hyB
      · exact Or.inl ⟨⟨y, hyA⟩, hy, rfl⟩
      · exact Or.inr ⟨⟨y, hyB⟩, hy, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ha
      · exact hb
  rw [hEq]
  exact (hA.isClosedMap_subtype_val _ (hC.preimage hFA)).union
    (hB.isClosedMap_subtype_val _ (hC.preimage hFB))

variable {X : Type} [TopologicalSpace X] {S : Set X}

open Classical in
private noncomputable def extFun (f : HomeoRelBoundary S) (x : X) : X :=
  if hx : x ∈ S then (f.1 ⟨x, hx⟩).1 else x

private lemma extFun_continuous (hS : IsClosed S) (f : HomeoRelBoundary S) :
    Continuous (extFun f) := by
  have hB : IsClosed (interior S)ᶜ := isClosed_compl_iff.mpr isOpen_interior
  have hcov : S ∪ (interior S)ᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr (fun h => hx (interior_subset h))
  refine continuous_of_closed_cover hS hB hcov ?_ ?_
  · have hEq : (fun a : S => extFun f a.1) = fun a : S => (f.1 a).1 := by
      funext a
      simp [extFun, a.2]
    rw [hEq]
    exact continuous_subtype_val.comp f.1.continuous
  · have hEq : (fun b : ↥(interior S)ᶜ => extFun f b.1) = Subtype.val := by
      funext b
      by_cases hb : b.1 ∈ S
      · have hfr : b.1 ∈ frontier S := ⟨subset_closure hb, b.2⟩
        simp [extFun, hb, f.2 ⟨b.1, hb⟩ hfr]
      · simp [extFun, hb]
    rw [hEq]
    exact continuous_subtype_val

private def symmRel (f : HomeoRelBoundary S) : HomeoRelBoundary S :=
  ⟨f.1.symm, fun x hx => by
    have h := f.2 x hx
    calc f.1.symm x = f.1.symm (f.1 x) := by rw [h]
      _ = x := f.1.symm_apply_apply x⟩

private noncomputable def extHomeo (hS : IsClosed S) (f : HomeoRelBoundary S) : X ≃ₜ X where
  toFun := extFun f
  invFun := extFun (symmRel f)
  left_inv x := by
    by_cases hx : x ∈ S
    · have hfx : (f.1 ⟨x, hx⟩).1 ∈ S := (f.1 ⟨x, hx⟩).2
      simp only [extFun, hx, ↓reduceDIte, hfx, symmRel]
      exact congrArg Subtype.val (f.1.symm_apply_apply ⟨x, hx⟩)
    · simp [extFun, hx]
  right_inv x := by
    by_cases hx : x ∈ S
    · have hfx : (f.1.symm ⟨x, hx⟩).1 ∈ S := (f.1.symm ⟨x, hx⟩).2
      simp only [extFun, hx, ↓reduceDIte, hfx, symmRel]
      exact congrArg Subtype.val (f.1.apply_symm_apply ⟨x, hx⟩)
    · simp [extFun, hx]
  continuous_toFun := extFun_continuous hS f
  continuous_invFun := extFun_continuous hS (symmRel f)

end ExtensionById

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_283567.main := by
  intro X _ S hS
  refine ⟨extHomeo hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro f x hx
    simp [extHomeo, extFun, hx]
  · intro f x hx
    simp [extHomeo, extFun, hx]
  · ext x
    by_cases hx : x ∈ S <;> simp [extHomeo, extFun, hx]
  · intro f g
    ext x
    by_cases hx : x ∈ S
    · have hfx : (f.1 ⟨x, hx⟩).1 ∈ S := (f.1 ⟨x, hx⟩).2
      simp [extHomeo, extFun, hx, hfx]
    · simp [extHomeo, extFun, hx]
  · intro f g ⟨H, hH_cont, hH0, hH1, hHfr⟩
    open Classical in
    let H' : unitInterval × X → X :=
      fun p => if hx : p.2 ∈ S then (H (p.1, ⟨p.2, hx⟩)).1 else p.2
    have hA : IsClosed ((univ : Set unitInterval) ×ˢ S) := isClosed_univ.prod hS
    have hB : IsClosed ((univ : Set unitInterval) ×ˢ (interior S)ᶜ) :=
      isClosed_univ.prod (isClosed_compl_iff.mpr isOpen_interior)
    have hcov : ((univ : Set unitInterval) ×ˢ S) ∪
        ((univ : Set unitInterval) ×ˢ (interior S)ᶜ) = univ := by
      ext ⟨t, x⟩
      simp only [mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
      by_cases hx : x ∈ S
      · exact Or.inl hx
      · exact Or.inr (fun h => hx (interior_subset h))
    have hH'_cont : Continuous H' := by
      refine continuous_of_closed_cover hA hB hcov ?_ ?_
      · have hEq : (fun a : (univ : Set unitInterval) ×ˢ S => H' a.1) =
            fun a => (H (a.1.1, ⟨a.1.2, a.2.2⟩)).1 := by
          funext a
          simp [H', a.2.2]
        rw [hEq]
        have hmap : Continuous (fun a : (univ : Set unitInterval) ×ˢ S =>
            (a.1.1, (⟨a.1.2, a.2.2⟩ : S))) :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        exact continuous_subtype_val.comp (hH_cont.comp hmap)
      · have hEq : (fun b : (univ : Set unitInterval) ×ˢ (interior S)ᶜ => H' b.1) =
            fun b => b.1.2 := by
          funext b
          by_cases hb : b.1.2 ∈ S
          · have hfr : b.1.2 ∈ frontier S := ⟨subset_closure hb, b.2.2⟩
            simp [H', hb, hHfr b.1.1 ⟨b.1.2, hb⟩ hfr]
          · simp [H', hb]
        rw [hEq]
        exact continuous_snd.comp continuous_subtype_val
    refine ⟨H', hH'_cont, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · simp [H', hx, hH0, extHomeo, extFun]
      · simp [H', hx, extHomeo, extFun]
    · intro x
      by_cases hx : x ∈ S
      · simp [H', hx, hH1, extHomeo, extFun]
      · simp [H', hx, extHomeo, extFun]
