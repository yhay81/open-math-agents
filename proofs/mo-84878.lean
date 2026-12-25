import OMAStatements.S_mo_84878
import Mathlib

namespace OMA.P_mo_84878

open OMA.S_mo_84878

lemma qInt_mul (q : ℤ) (m : ℕ) : (q - 1) * qInt q m = q ^ m - 1 := by
  unfold qInt
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma qInt_one (m : ℕ) : qInt 1 m = (m : ℤ) := by
  simp [qInt]

end OMA.P_mo_84878

open OMA.P_mo_84878 OMA.S_mo_84878 in
theorem OMA.solution : type_of% @OMA.S_mo_84878.main := by
  intro n m a b p p' q
  refine ⟨qInt_mul q m, qInt_one m, by unfold projCount; rw [qInt_one]; push_cast; rfl,
    ?_, ?_, ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · unfold glCount glTitsQuot
    rw [show (q - 1) ^ n = ∏ _ ∈ Finset.range n, (q - 1) by simp [Finset.prod_const],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hlt : i < n := Finset.mem_range.mp hi
    calc q ^ n - q ^ i
        = q ^ i * (q ^ (n - i) - 1) := by
          rw [mul_sub, mul_one, ← pow_add, show i + (n - i) = n by omega]
      _ = q ^ i * ((q - 1) * qInt q (n - i)) := by rw [← qInt_mul]
      _ = (q - 1) * (q ^ i * qInt q (n - i)) := by ring
  · unfold glTitsQuot
    calc ∏ i ∈ Finset.range n, (1 : ℤ) ^ i * qInt 1 (n - i)
        = ∏ i ∈ Finset.range n, ((n - i : ℕ) : ℤ) :=
          Finset.prod_congr rfl fun i _ => by rw [one_pow, one_mul, qInt_one]
      _ = ((∏ i ∈ Finset.range n, (n - i) : ℕ) : ℤ) := by push_cast; rfl
      _ = (n.factorial : ℤ) := by
          congr 1
          induction n with
          | zero => simp
          | succ k ih =>
            rw [Finset.prod_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ, mul_comm]
  · intro hp
    exact ⟨dvd_zero p, fun h => hp.not_dvd_one h,
      fun ha => dvd_mul_of_dvd_left ha b, fun hab => hp.dvd_mul.mp hab⟩
  · intro hp hp' heq
    have h1 : p' ∣ p := by
      have : p ∈ monoidPrime p := dvd_refl p
      rw [heq] at this; exact this
    have h2 : p ∣ p' := by
      have : p' ∈ monoidPrime p' := dvd_refl p'
      rw [← heq] at this; exact this
    exact Nat.dvd_antisymm h2 h1
  · exact ⟨rfl, one_ne_zero, fun h => mul_eq_zero.mp h⟩
