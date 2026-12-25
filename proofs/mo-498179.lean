import OMAStatements.S_mo_498179
import Mathlib

namespace OMA.P_mo_498179

open OMA.S_mo_498179 CategoryTheory

end OMA.P_mo_498179

open OMA.P_mo_498179 OMA.S_mo_498179 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_498179.main := by
  intro Z X ι Y f g κ W h U V S _ _ _ _ _ _ φ ψ C _ A B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; exact ⟨PUnit.unit, z, rfl⟩
  · intro hsurj x
    rcases hsurj (g x) with ⟨i, y, hfy⟩
    exact ⟨i, ⟨(x, y), hfy.symm⟩, rfl⟩
  · intro hf hh z
    rcases hf z with ⟨i, y, hy⟩
    rcases hh i y with ⟨j, w, hw⟩
    exact ⟨⟨i, j⟩, w, by dsimp only; rw [hw, hy]⟩
  · intro hsurj u
    rcases hsurj (ψ u) with ⟨v, hv⟩
    refine ⟨⟨(u, v), ?_⟩, rfl⟩
    change ψ u - φ v = 0
    rw [hv, sub_self]
  · exact Yoneda.fullyFaithful.map_bijective A B
  · exact ⟨Yoneda.fullyFaithful.homEquiv⟩
