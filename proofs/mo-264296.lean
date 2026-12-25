import OMAStatements.S_mo_264296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264296.main := by
  intro KX3 negKXC degN g
  dsimp only
  unfold OMA.S_mo_264296.anticanonicalCube
  refine ⟨fun hadj ↦ by omega, fun n hn ↦ by omega, by omega, fun hadj ↦ by omega, fun a b ↦ by ring⟩
