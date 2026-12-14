import OMAStatements.S_mo_325147
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  refine ⟨?_, ?_⟩
  · intro n c v hsum
    by_contra h
    push Not at h
    rcases h with ⟨hv, hu⟩
    have hv0 : c v = 0 := by omega
    have hle1 : ∀ u ∈ (Finset.univ : Finset (Fin n)).erase v, c u ≤ 1 := by
      intro u hmem
      have hne : u ≠ v := (Finset.mem_erase.mp hmem).1
      have hlt := hu u hne
      omega
    have hsplit : ∑ i : Fin n, c i = c v + ∑ i ∈ (Finset.univ : Finset (Fin n)).erase v, c i :=
      (Finset.add_sum_erase Finset.univ c (Finset.mem_univ v)).symm
    have hbound : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase v, c i ≤
        ∑ _i ∈ (Finset.univ : Finset (Fin n)).erase v, (1 : ℕ) :=
      Finset.sum_le_sum hle1
    have hcard : ((Finset.univ : Finset (Fin n)).erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < n := Fin.pos v
    simp [hcard] at hbound
    omega
  · intro n v
    refine ⟨fun u => if u = v then 0 else 1, ?_, ?_, ?_⟩
    · have hsplit : ∑ i : Fin n, (if i = v then 0 else 1) =
          (if v = v then 0 else 1) +
            ∑ i ∈ (Finset.univ : Finset (Fin n)).erase v, (if i = v then 0 else 1) :=
        (Finset.add_sum_erase Finset.univ (fun i => if i = v then 0 else 1) (Finset.mem_univ v)).symm
      rw [hsplit]
      have hsum1 : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase v, (if i = v then 0 else 1) =
          ∑ _i ∈ (Finset.univ : Finset (Fin n)).erase v, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ v := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hsum1]
      simp [Finset.card_erase_of_mem (Finset.mem_univ v), Fintype.card_fin]
    · simp
    · intro u
      dsimp only
      split_ifs <;> omega
