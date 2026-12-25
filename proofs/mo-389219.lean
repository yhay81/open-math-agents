import OMAStatements.S_mo_389219
import Mathlib

open OMA.S_mo_389219

private noncomputable def Finv (p : ℂ × ℂ) : ℂ × ℂ := (p.2, 5 * (p.2 ^ 2 - p.1 - 1))

private lemma F_bij : Function.Bijective F := by
  refine Function.bijective_iff_has_inverse.mpr ⟨Finv, ?_, ?_⟩
  · intro ⟨z, w⟩
    change (z, 5 * (z ^ 2 - (z ^ 2 - w / 5 - 1) - 1)) = (z, w)
    ext <;> simp <;> ring
  · intro ⟨u, v⟩
    change (v ^ 2 - (5 * (v ^ 2 - u - 1)) / 5 - 1, v) = (u, v)
    ext <;> simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  exact (F_bij.iterate n).existsUnique (0, 0)
