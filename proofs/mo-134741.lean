import OMAStatements.S_mo_134741
import Mathlib

open OMA.S_mo_134741

theorem OMA.solution : type_of% @OMA.S_mo_134741.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l h
    unfold isDiscreteSeries at h
    unfold isNondegenLDS isWeaklyDom
    omega
  · intro l h
    exact h.1
  · exact ⟨(1, 0), by unfold isNondegenLDS isWeaklyDom; omega, by unfold isDiscreteSeries; omega⟩
  · exact ⟨(0, 0), by unfold isWeaklyDom; omega, by unfold isNondegenLDS isWeaklyDom; omega⟩
  · intro l h
    unfold isNondegenLDS isWeaklyDom at h
    unfold minimalKType
    exact ⟨by omega, rfl⟩
  · intro l
    unfold isNondegenLDS isWeaklyDom isDiscreteSeries
    omega
