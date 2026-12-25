import OMAStatements.S_mo_280031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  by_cases h0 : a i0 = 0
  · refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, ?_, ?_⟩
    · simp [h0]
    · intro i
      by_cases hi : i = i0
      · simp [hi]; linarith
      · simp [hi]; linarith
  · refine ⟨fun i => if i = i0 then a i1 else if i = i1 then -a i0 else 0,
      ⟨i1, by simp [h01.symm, h0]⟩, ?_, ?_⟩
    · have hcalc : ∑ i : Fin n, a i * (if i = i0 then a i1 else if i = i1 then -a i0 else 0) =
          a i0 * a i1 + a i1 * (-a i0) := by
        have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair h01]
          simp [h01.symm]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
      rw [hcalc]; ring
    · intro i
      by_cases hi0 : i = i0
      · subst hi0
        simp only [ite_true]
        have hle : |a i1| ≤ ∑ j : Fin n, |a j| :=
          Finset.single_le_sum (f := fun j : Fin n => |a j|) (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i1)
        linarith
      · by_cases hi1 : i = i1
        · subst hi1
          simp only [h01.symm, ite_false, ite_true, abs_neg]
          have hle : |a i0| ≤ ∑ j : Fin n, |a j| :=
            Finset.single_le_sum (f := fun j : Fin n => |a j|) (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i0)
          linarith
        · simp [hi0, hi1]; linarith
