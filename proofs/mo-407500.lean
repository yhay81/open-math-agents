import OMAStatements.S_mo_407500
import Mathlib

open OMA.S_mo_407500

theorem OMA.solution : type_of% @OMA.S_mo_407500.main := by
  intro u x hu hx
  subst hu hx
  refine ⟨⟨fun a b c => ?_⟩, ⟨fun a b => ?_⟩, fun a => ?_, rfl, rfl, ?_⟩
  · ext <;> simp [fuse] <;> ring
  · ext <;> simp [fuse] <;> ring
  · ext <;> simp [fuse]
  · rintro ⟨y, hy⟩
    simp [fuse] at hy
