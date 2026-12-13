import OMAStatements.S_mo_405567
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Sym2

theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have hdiag : ∀ (α : Type) (f : α → Set α), {a : α | a ∉ f a} ∉ Set.range f := by
    intro α f ⟨a, ha⟩
    have hmem : a ∈ f a ↔ a ∈ {x : α | x ∉ f x} := by rw [ha]
    simp only [Set.mem_ofPred_eq] at hmem
    exact (iff_not_self (a := a ∈ f a)) hmem
  refine ⟨hdiag, ?_, ?_, ?_⟩
  · intro α f hsurj
    exact hdiag α f (hsurj {a : α | a ∉ f a})
  · intro α
    refine ⟨fun e => hdiag α e (e.surjective {a : α | a ∉ e a})⟩
  · intro α β j
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro S
      ext a
      simp
    · intro T
      ext b
      simp
    · intro p
      rw [Sym2.map_map]
      have hcomp : (j.symm ∘ j) = id := funext j.symm_apply_apply
      rw [hcomp, Sym2.map_id]
      rfl
    · intro q
      rw [Sym2.map_map]
      have hcomp : (j ∘ j.symm) = id := funext j.apply_symm_apply
      rw [hcomp, Sym2.map_id]
      rfl
