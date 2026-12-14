import OMAStatements.S_mo_212951

open OMA.S_mo_212951 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  refine ⟨fun inst => ?_⟩
  have h : (1 : Fin 2) ⟶ (0 : Fin 2) := 0
  have hle : (1 : Fin 2) ≤ (0 : Fin 2) := leOfHom h
  exact (by decide : ¬ ((1 : Fin 2) ≤ (0 : Fin 2))) hle
