import OMAStatements.S_mo_412023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have h1 : derivedSeries G 1 = ⊥ := by
    rw [derivedSeries_succ, derivedSeries_zero, eq_bot_iff]
    refine Subgroup.commutator_le.mpr ?_
    rintro a _ b _
    exact Subgroup.mem_bot.mpr (by simp [commutatorElement_def, mul_comm])
  have hbot : derivedSeries G k = ⊥ := by
    induction k, hk using Nat.le_induction with
    | base => exact h1
    | succ m _ ih =>
      rw [derivedSeries_succ, ih, eq_bot_iff]
      refine Subgroup.commutator_le.mpr ?_
      rintro a ha b hb
      rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]
      simp [commutatorElement_def]
  rw [hbot, Subgroup.mem_bot]
