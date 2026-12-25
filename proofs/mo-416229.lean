import OMAStatements.S_mo_416229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416229.main := by
  intro k b n _hn _hnk _hb
  simp only [OMA.S_mo_416229.chiCompBody, OMA.S_mo_416229.chiSurf]
  refine ⟨by omega, by omega, by omega, trivial, fun h ↦ by omega⟩
