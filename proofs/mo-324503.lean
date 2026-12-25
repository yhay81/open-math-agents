import OMAStatements.S_mo_324503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n hn1 hn6
  have hcheck : ∀ k ∈ Finset.Icc 1 6,
      OMA.S_mo_324503.SPP k = OMA.S_mo_324503.TSPP k * OMA.S_mo_324503.TSSCPP2 k := by
    intro k hk
    have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    interval_cases k <;>
      simp [OMA.S_mo_324503.SPP, OMA.S_mo_324503.TSPP, OMA.S_mo_324503.TSSCPP2,
        Finset.prod_Icc_succ_top] <;> norm_num
  exact hcheck n (Finset.mem_Icc.mpr ⟨hn1, hn6⟩)
