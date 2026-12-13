import OMAStatements.S_mo_222839
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama

open OMA.S_mo_222839

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x hx
  have htop : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ :=
    IsLocalRing.maximalIdeal_le_jacobson ⊥
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot htop hjac (le_of_eq hx.symm))
