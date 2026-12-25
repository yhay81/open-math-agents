import OMAStatements.S_mo_135559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135559.main := by
  constructor
  · intro a b c
    refine ⟨min_comm a b, min_assoc a b c, min_self a, min_top_right a, add_zero a, WithTop.add_top a, ?_⟩
    rcases le_total b c with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add le_rfl h)]
    · rw [min_eq_right h, min_eq_right (add_le_add le_rfl h)]
  · intro n m S w v L hbal
    have hmap : L (∑ i ∈ S, w i • v i) = ∑ i ∈ S, w i • L (v i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ map_zsmul L (w i) (v i)
    rw [← hmap, hbal, map_zero]
