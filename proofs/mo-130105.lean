import OMAStatements.S_mo_130105
import Mathlib

open OMA.S_mo_130105 in
theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hdiff, heq⟩
  have hx : ∑ i : Fin n, x i = x j + ∑ i ∈ Finset.univ.erase j, x i :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).symm
  have hy : ∑ i : Fin n, y i = y j + ∑ i ∈ Finset.univ.erase j, y i :=
    (Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)).symm
  have hrest : ∑ i ∈ Finset.univ.erase j, x i = ∑ i ∈ Finset.univ.erase j, y i :=
    Finset.sum_congr rfl fun i hi => heq i (Finset.ne_of_mem_erase hi)
  rw [hx, hy, hrest]
  rcases hdiff with h1 | h2 <;> omega
