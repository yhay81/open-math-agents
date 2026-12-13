import OMAStatements.S_mo_496657
import Mathlib.Algebra.DirectSum.Basic

theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  intro M _ ⟨m, hm⟩ k
  have hsub : Subsingleton (M (m - (m - k))) :=
    (DirectSum.of_injective (β := fun n : ℤ => M (m - n)) (m - k)).subsingleton
  have heq : m - (m - k) = k := sub_sub_cancel m k
  exact heq ▸ hsub
