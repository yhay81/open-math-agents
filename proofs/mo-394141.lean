import OMAStatements.S_mo_394141
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_394141.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ I A B Z hI f g
    exact hI.hom_ext _ _
  · intro C _ I A B Z hI
    exact ⟨{
      toFun := fun p => p.1
      invFun := fun p => ⟨p, hI.hom_ext _ _⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
    }⟩
  · intro M mapM η μ hmap_comp hmap_eta hmap_mu hleft X A act f hunit hassoc
    let fh : M X → A := fun m => act (mapM f m)
    refine ⟨fh, ⟨?_, ?_⟩, ?_⟩
    · intro x
      change act (mapM f (η x)) = f x
      rw [hmap_eta f x, hunit (f x)]
    · intro y
      change act (mapM f (μ y)) = act (mapM (fun m => act (mapM f m)) y)
      rw [hmap_mu f y, ← hassoc (mapM (mapM f) y), hmap_comp (mapM f) act y]
      rfl
    · intro g ⟨hg_eta, hg_mu⟩
      funext m
      calc g m = g (μ (mapM η m)) := by rw [hleft m]
        _ = act (mapM g (mapM η m)) := hg_mu (mapM η m)
        _ = act (mapM (g ∘ η) m) := by rw [hmap_comp η g m]
        _ = act (mapM f m) := by rw [show g ∘ η = f from funext hg_eta]
