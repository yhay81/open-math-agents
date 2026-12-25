import OMAStatements.S_mo_325408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325408.main := by
  intro a d q C k hq0 hq1 hC h
  have hsum : Summable (fun n : ℕ => C * ((n : ℝ) ^ k * q ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq0])).mul_left C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    (hsum.comp_injective (add_left_injective N))
  obtain ⟨hd, hdb, ha⟩ := hN (n + N) (Nat.le_add_left N n)
  rw [abs_div, abs_of_pos hd, div_eq_mul_one_div]
  calc
    |a (n + N)| * (1 / d (n + N)) ≤ q ^ (n + N) * (C * ((n + N : ℕ) : ℝ) ^ k) :=
      mul_le_mul ha hdb (by positivity) (by positivity)
    _ = C * (((n + N : ℕ) : ℝ) ^ k * q ^ (n + N)) := by ring
