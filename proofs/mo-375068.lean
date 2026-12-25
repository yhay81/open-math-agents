import OMAStatements.S_mo_375068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' _ _ hX hX'
  rcases hX.2 X' inferInstance hX'.1 with ⟨e1⟩
  rcases hX'.2 X inferInstance hX.1 with ⟨e2⟩
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩
