import OMAStatements.S_mo_158836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k _ hk x
  simp only [Algebra.trace_self, LinearMap.id_apply]
  exact ⟨fun h => h.1, fun hx => ⟨hx, by rw [hx, zero_pow hk.ne']⟩⟩
