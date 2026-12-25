import OMAStatements.S_mo_69860
import Mathlib

open OMA.S_mo_69860

theorem OMA.solution : type_of% @OMA.S_mo_69860.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ε hε
    refine ⟨?_, ?_, ?_⟩
    · unfold algInt
      calc |∑ i : Fin m, ε i|
          ≤ ∑ i : Fin m, |ε i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _i : Fin m, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases hε i with h | h <;> simp [h]
        _ = (m : ℤ) := by simp
    · unfold algInt
      have hdiff : (m : ℤ) - ∑ i : Fin m, ε i = ∑ i : Fin m, (1 - ε i) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [hdiff]
      have hterm : ∀ i : Fin m, Even (1 - ε i) := by
        intro i
        rcases hε i with h | h
        · rw [h]; exact ⟨0, by norm_num⟩
        · rw [h]; exact ⟨1, by norm_num⟩
      refine Finset.sum_induction (fun i : Fin m => 1 - ε i) Even
        (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ (fun i _ => hterm i)
    · unfold algInt
      simp [Finset.sum_neg_distrib]
  · intro ε h0
    have h1 : algInt ε = 1 := by
      simp [algInt, h0]
    refine ⟨h1, fun k hk => ?_⟩
    rw [h1] at hk
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hk)
  · intro n l
    rw [mul_comm (n - l) l, ← pow_add, ← two_mul, pow_mul]
    norm_num
