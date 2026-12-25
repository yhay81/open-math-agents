import OMAStatements.S_mo_230608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230608.main := by
  intro V S T w a b c hsym hb hc
  calc
    (∑ i ∈ S, w i) * b
        = ∑ i ∈ S, w i * b := Finset.sum_mul S w b
    _ = ∑ i ∈ S, w i * (∑ j ∈ T, a i j) := by
          refine Finset.sum_congr rfl fun i hi => by rw [hb i hi]
    _ = ∑ i ∈ S, ∑ j ∈ T, w i * a i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum T (a i) (w i)
    _ = ∑ i ∈ S, ∑ j ∈ T, w j * a j i := by
          refine Finset.sum_congr rfl fun i hi =>
            Finset.sum_congr rfl fun j hj => hsym i hi j hj
    _ = ∑ j ∈ T, ∑ i ∈ S, w j * a j i := Finset.sum_comm
    _ = ∑ j ∈ T, w j * (∑ i ∈ S, a j i) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum S (a j) (w j)).symm
    _ = ∑ j ∈ T, w j * c := by
          refine Finset.sum_congr rfl fun j hj => by rw [hc j hj]
    _ = (∑ j ∈ T, w j) * c := (Finset.sum_mul T w c).symm
