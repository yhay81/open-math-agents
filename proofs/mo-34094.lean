import OMAStatements.S_mo_34094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34094.main := by
  intro X J _ aj X_pos X_neg σ τ n hinv hswap heq
  have hdiv_map : ∀ D : Multiset X, OMA.S_mo_34094.divClass aj (D.map σ) = τ (OMA.S_mo_34094.divClass aj D) := by
    intro D
    unfold OMA.S_mo_34094.divClass
    rw [Multiset.map_map, map_multiset_sum, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun x _ ↦ heq x
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys
    rw [sub_eq_zero, eq_comm]
  · intro hsurj xs _hcard
    rcases hsurj (OMA.S_mo_34094.divClass aj xs) with ⟨ys, hycard, hypos, hyeq⟩
    exact ⟨ys, hycard, hypos, sub_eq_zero.mpr hyeq.symm⟩
  · intro xs ys hypos hzero
    refine ⟨Multiset.card_map _ _, ?_, ?_⟩
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact (hswap z).mp (hypos z hz)
    · rw [hdiv_map, hdiv_map, ← map_sub, hzero, map_zero]
