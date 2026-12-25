import OMAStatements.S_mo_513070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513070.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ L₂ _ _ e a b c
    exact and_congr e.le_iff_le.symm e.le_iff_le.symm
  · intro L₁ L₂ _ _ e a b c
    exact and_congr e.lt_iff_lt.symm e.lt_iff_lt.symm
  · intro L₁ L₂ _ _ e P hP
    let m : L₁ := sSup {x : L₁ | P x}
    have hm : P m := hP {x : L₁ | P x} fun _ hx => hx
    have hmax : ∀ x : L₁, P x → x ≤ m := fun x hx => le_sSup hx
    refine ⟨m, hm, hmax, ?_, ?_⟩
    · simpa using hm
    · intro y hy
      have : e.symm y ≤ m := hmax (e.symm y) hy
      exact (e.symm_apply_le).mp this
