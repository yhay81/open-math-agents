import Mathlib

/-! Counts of dyadic scales where the log density changes appreciably.
The telescoping bound holds in intervals placed at an arbitrary index. -/
namespace Erdos142DyadicPlateaux
open Finset

theorem telescope (D : ℕ → ℝ) (b w : ℕ) :
    ∑ i∈range w, (D (b+i+1)-D (b+i))=D (b+w)-D b := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ,ih]
    simp only [Nat.add_assoc]
    ring

theorem rectangle (D : ℕ → ℝ) (b T w : ℕ) :
    ∑ j∈range T, (D (b+j+w)-D (b+j)) =
      ∑ i∈range w, (D (b+i+T)-D (b+i)) := by
  calc
    _ = ∑ j∈range T, ∑ i∈range w,(D (b+j+i+1)-D (b+j+i)) := by
      apply sum_congr rfl
      intro j _
      exact (telescope ..).symm
    _ = ∑ i∈range w, ∑ j∈range T,(D (b+i+j+1)-D (b+i+j)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [Nat.add_right_comm b j i]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      exact telescope ..

theorem exceptional (D : ℕ → ℝ) (mono : Monotone D) (b T w : ℕ)
    (η C : ℝ) (lim : ∀ j, D (j+T)-D j≤C) :
    ((range T).filter fun j => η ≤ D (b+j+w)-D (b+j)).card * η ≤ w*C := by
  classical
  let g (j:ℕ) := D (b+j+w)-D (b+j)
  let S := (range T).filter fun j => η≤g j
  calc
    _ = ∑ _j∈S, η := by simp [S,g]
    _ ≤ ∑ j∈S,g j := by apply sum_le_sum; intro j hj; exact (mem_filter.mp hj).2
    _ ≤ ∑ j∈range T,g j := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro j _ _
      exact sub_nonneg.mpr (mono (Nat.le_add_right _ _))
    _ = ∑ i∈range w,(D (b+i+T)-D (b+i)) := rectangle ..
    _ ≤ ∑ _i∈range w,C := sum_le_sum (fun i _ => lim (b+i))
    _ = _ := by simp

/-- A partition into equal-length progressions cannot hide many deficient
pieces if its global extremal bound is close to equality. -/
theorem partition_defect {ι : Type*} (I : Finset ι) (mass : ι → ℝ)
    (cap gap : ℝ) (h : ∀ i∈I,mass i≤cap) :
    ((I.filter fun i => gap≤cap-mass i).card:ℝ)*gap ≤ I.card*cap-∑ i∈I,mass i := by
  classical
  let B := I.filter fun i => gap≤cap-mass i
  calc
    _ = ∑ _i ∈ B, gap := by simp [B]
    _ ≤ ∑ i ∈ B, (cap-mass i) := sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ I, (cap-mass i) := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun i hi _ => sub_nonneg.mpr (h i hi))
    _ = _ := by simp [sum_sub_distrib]

end Erdos142DyadicPlateaux
#print axioms Erdos142DyadicPlateaux.exceptional
#print axioms Erdos142DyadicPlateaux.partition_defect
