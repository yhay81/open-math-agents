import OMAStatements.S_mo_507073

/-!
Proof for MathOverflow 507073: `H.normalCore` is the unique largest normal subgroup of `G`
contained in `H`.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  intro G _ H
  have hmax : ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore := by
    intro N hN hNH
    exact @Subgroup.normal_le_normalCore G _ H N hN |>.mpr hNH
  have hcore : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨H.normalCore_normal, H.normalCore_le, hmax⟩
  refine ⟨⟨H.normalCore, hcore, ?_⟩, hcore⟩
  intro L ⟨hLn, hLH, hLmax⟩
  exact le_antisymm (hmax L hLn hLH) (hLmax H.normalCore H.normalCore_normal H.normalCore_le)
