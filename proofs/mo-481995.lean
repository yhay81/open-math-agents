import OMAStatements.S_mo_481995
import Mathlib

open OMA.S_mo_481995

theorem OMA.solution : type_of% @OMA.S_mo_481995.main := by
  intro R _ _ v p t m hmul hp hm ht
  have ht0 : t ≠ 0 := fun h => hp (by rw [← ht, h, zero_pow (by omega)])
  have hpow : ∀ k : ℕ, 1 ≤ k → v (t ^ k) = (k : ℤ) * v t := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, hmul (t ^ (k + 1)) t (pow_ne_zero _ ht0) ht0, ih (Nat.succ_pos k)]
        push_cast; ring
  have hv : v p = (m : ℤ) * v t := by rw [← ht]; exact hpow m (by omega)
  refine ⟨⟨v t, hv⟩, ?_⟩
  intro h1
  rw [hv] at h1
  have hdvd : (m : ℤ) ∣ 1 := ⟨v t, h1.symm⟩
  have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  omega
