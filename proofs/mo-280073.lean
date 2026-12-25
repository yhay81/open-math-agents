import OMAStatements.S_mo_280073
import Mathlib.GroupTheory.Solvable

theorem OMA.solution : type_of% @OMA.S_mo_280073.main := by
  intro G H _ _ f hsurj hker_ne hgen h12 hnsolv homega
  have hmap_ds : ∀ n, (derivedSeries G n).map f = derivedSeries H n := by
    intro n
    induction n with
    | zero =>
      rw [derivedSeries_zero, derivedSeries_zero, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hsurj]
    | succ n ih =>
      rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, ih]
  have hperf_le : ∀ n (P : Subgroup G), P ≤ f.ker → ⁅P, P⁆ = P → P ≤ derivedSeries G n := by
    intro n P hP hperf
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [derivedSeries_succ, ← hperf]
      exact Subgroup.commutator_mono ih ih
  have hker_le_ds : ∀ n, f.ker ≤ derivedSeries G n :=
    fun n => hgen _ fun P hP hperf => hperf_le n P hP hperf
  have hker_le_om : f.ker ≤ OMA.S_mo_280073.omegaCore G := le_iInf hker_le_ds
  have hom_le_ker : OMA.S_mo_280073.omegaCore G ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    have hfx : f x ∈ OMA.S_mo_280073.omegaCore H := by
      rw [OMA.S_mo_280073.omegaCore, Subgroup.mem_iInf]
      intro n
      rw [← hmap_ds n]
      exact ⟨x, Subgroup.mem_iInf.mp hx n, rfl⟩
    rw [homega] at hfx
    exact hfx
  have hom_eq : OMA.S_mo_280073.omegaCore G = f.ker := le_antisymm hom_le_ker hker_le_om
  have hds_const : ∀ n, derivedSeries H (n + 1) = derivedSeries H n →
      ∀ m, n ≤ m → derivedSeries H m = derivedSeries H n := by
    intro n hn m hnm
    induction hnm with
    | refl => rfl
    | @step m _ ih =>
      rw [derivedSeries_succ, ih, ← derivedSeries_succ, hn]
  refine ⟨?_, ?_, hom_eq, ?_, ?_⟩
  · intro h
    apply h12
    rw [← hmap_ds 1, ← hmap_ds 2, h]
  · intro n
    refine lt_of_le_of_ne (Subgroup.commutator_le_self (derivedSeries G n)) ?_
    intro heq
    have hHeq : derivedSeries H (n + 1) = derivedSeries H n := by
      rw [← hmap_ds (n + 1), ← hmap_ds n, heq]
    have hbot : derivedSeries H n ≤ OMA.S_mo_280073.omegaCore H := by
      refine le_iInf fun m => ?_
      rcases le_total n m with hnm | hmn
      · rw [hds_const n hHeq m hnm]
      · exact derivedSeries_antitone H hmn
    rw [homega] at hbot
    exact hnsolv ⟨n, le_bot_iff.mp hbot⟩
  · rw [hom_eq]; exact hker_ne
  · refine le_antisymm ?_ ?_
    · exact Subgroup.commutator_le_self _
    · rw [hom_eq]
      exact hgen _ fun P hP hperf => hperf ▸ Subgroup.commutator_mono hP hP
