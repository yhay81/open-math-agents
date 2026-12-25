import OMAStatements.S_mo_218884
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i : Fin n, Set.Icc (a i) (b i) := by
    intro x hx
    obtain ⟨i, hi1, hi2⟩ := hcov x 0 (by nlinarith [hx.1, hx.2])
    exact Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩
  have hvol : volume (Set.Icc (-r) r) ≤ ∑ i : Fin n, volume (Set.Icc (a i) (b i)) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le volume _)
  rw [Real.volume_Icc] at hvol
  simp_rw [Real.volume_Icc] at hvol
  have hsum_eq : ∑ i : Fin n, ENNReal.ofReal (b i - a i) =
      ENNReal.ofReal (∑ i : Fin n, (b i - a i)) :=
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))).symm
  rw [hsum_eq] at hvol
  have hnn : 0 ≤ ∑ i : Fin n, (b i - a i) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hab i))
  have hle := (ENNReal.ofReal_le_ofReal_iff hnn).mp hvol
  linarith
