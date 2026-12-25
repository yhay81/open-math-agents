import OMAStatements.S_mo_425108
import Mathlib

open OMA.S_mo_425108

theorem OMA.solution : type_of% @OMA.S_mo_425108.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ E _ _ _ ρ U
    exact ⟨fun v hv => ⟨by rw [U.1.norm_map, hv], by rw [U.1.symm.norm_map, hv]⟩,
      fun g v => ⟨U.2 g v, (equivOrth ρ).inv_mem U.2 g v⟩⟩
  · intro Γ E _ _ _ _ ρ
    rw [eq_top_iff]
    intro U _ g v
    rw [Subsingleton.elim g 1, map_one]
    rfl
  · intro n
    exact ⟨by ring, fun h => by omega, fun k h => by omega⟩
