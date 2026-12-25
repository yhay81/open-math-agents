import OMAStatements.S_mo_426921
import Mathlib

namespace OMA.P_mo_426921

open OMA.S_mo_426921

lemma fac_mul_choose_eq_rising (k n : ℕ) :
    n.factorial * Nat.choose (k + n) n = risingFac k n := by
  induction n with
  | zero => simp [risingFac]
  | succ n ih =>
    have hmul : (n + 1) * Nat.choose (k + (n + 1)) (n + 1) = (k + n + 1) * Nat.choose (k + n) n := by
      have := Nat.add_one_mul_choose_eq (k + n) n
      simpa [Nat.add_assoc, mul_comm] using this.symm
    calc (n + 1).factorial * Nat.choose (k + (n + 1)) (n + 1)
        = n.factorial * ((n + 1) * Nat.choose (k + (n + 1)) (n + 1)) := by
            rw [Nat.factorial_succ]; ring
      _ = n.factorial * ((k + n + 1) * Nat.choose (k + n) n) := by rw [hmul]
      _ = (n.factorial * Nat.choose (k + n) n) * (k + n + 1) := by ring
      _ = risingFac k n * (k + n + 1) := by rw [ih]
      _ = risingFac k (n + 1) := by unfold risingFac; rw [Finset.prod_range_succ]

lemma deriv_iter_eq_zero (m : ℕ) (f : Polynomial ℚ) (hf : f.natDegree < m) :
    Polynomial.derivative^[m] f = 0 := by
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases hd0 : f.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
      clear ih hf hd0 f
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihm]
    · refine ih (Polynomial.derivative f) ?_
      have := Polynomial.natDegree_derivative_le f
      omega

end OMA.P_mo_426921

open OMA.P_mo_426921 OMA.S_mo_426921 in
theorem OMA.solution : type_of% @OMA.S_mo_426921.main := by
  intro k n f K _ M' M M'' _ _ _ _ _ _ _ _ _ ι π
  refine ⟨fac_mul_choose_eq_rising k n, fac_mul_choose_eq_rising k (2 * n),
    fun hn => by omega,
    deriv_iter_eq_zero (f.natDegree + 1) f (Nat.lt_succ_self _), ?_, ?_, ?_⟩
  · rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
      ring
  · intro hinj hsurj hexact
    have hrk := LinearMap.finrank_range_add_finrank_ker π
    have hrange : Module.finrank K (LinearMap.range π) = Module.finrank K M'' := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    have hker : Module.finrank K (LinearMap.ker π) = Module.finrank K M' := by
      rw [← hexact]
      exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective ι hinj).symm
    omega
  · intro e hinc
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : e ⟨0, Nat.succ_pos (k + 1)⟩ + k ≤ e ⟨k, by omega⟩ :=
        ih (fun i => e i.castSucc) (fun i => hinc i.castSucc)
      have h2 : e ⟨k, by omega⟩ < e ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
        hinc ⟨k, Nat.lt_succ_self k⟩
      omega
