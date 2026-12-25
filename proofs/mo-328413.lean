import OMAStatements.S_mo_328413
import Mathlib

open OMA.S_mo_328413

theorem OMA.solution : type_of% @OMA.S_mo_328413.main := by
  intro p R _ _ hp
  have hmono : ∀ (k n : ℕ) (a : R),
      (Polynomial.derivative^[k]) (Polynomial.monomial n a) =
      Polynomial.monomial (n - k) ((Nat.descFactorial n k : R) * a) := by
    intro k
    induction k with
    | zero =>
        intro n a
        simp [Nat.descFactorial_zero]
    | succ k ih =>
        intro n a
        rw [Function.iterate_succ_apply', ih n a, Polynomial.derivative_monomial]
        have hsub : n - k - 1 = n - (k + 1) := by omega
        rw [hsub]
        have hdesc : Nat.descFactorial n (k + 1) = (n - k) * Nat.descFactorial n k :=
          Nat.descFactorial_succ n k
        rw [hdesc, Nat.cast_mul]
        congr 1
        ring
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  have hadd : ∀ (k : ℕ) (f g : Polynomial R),
      (Polynomial.derivative^[k]) (f + g) =
      (Polynomial.derivative^[k]) f + (Polynomial.derivative^[k]) g := by
    intro k
    induction k with
    | zero => intro f g; rfl
    | succ k ih =>
        intro f g
        rw [Function.iterate_succ_apply' (⇑Polynomial.derivative) k (f + g), ih f g, map_add,
          Function.iterate_succ_apply' (⇑Polynomial.derivative) k f,
          Function.iterate_succ_apply' (⇑Polynomial.derivative) k g]
  have hzero : ∀ f : Polynomial R, (Polynomial.derivative^[p]) f = 0 := by
    intro f
    refine Polynomial.induction_on' f ?_ ?_
    · intro g h hg hh
      rw [hadd p g h, hg, hh, add_zero]
    · intro n a
      rw [hmono p n a]
      have hdvd : p ∣ Nat.descFactorial n p := by
        by_cases hnp : p ≤ n
        · have hfac : Nat.factorial p ∣ Nat.descFactorial n p := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact dvd_mul_right _ _
          have hpf : p ∣ Nat.factorial p := Nat.dvd_factorial hp.pos le_rfl
          exact dvd_trans hpf hfac
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hnp)]
          exact dvd_zero p
      rcases hdvd with ⟨q, hq⟩
      have hcast : (Nat.descFactorial n p : R) = 0 := by
        rw [hq, Nat.cast_mul, hp0, zero_mul]
      rw [hcast, zero_mul, Polynomial.monomial_zero_right]
  refine ⟨hmono, hzero, ?_, ?_⟩
  · intro f g
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, hp0, map_zero, zero_mul,
      zero_mul, zero_mul, zero_add]
  · intro f g a m
    refine ⟨?_, ?_, ?_⟩
    · simp [cartierCoeff, Polynomial.coeff_add]
    · simp only [cartierCoeff, Polynomial.coeff_C_mul]
    · unfold cartierCoeff
      rw [Polynomial.coeff_derivative]
      have hsum : p * m + (p - 1) + 1 = p * (m + 1) := by
        have := hp.pos; rw [mul_add, mul_one]; omega
      have hcast : ((p * m + (p - 1) : ℕ) : R) + ((1 : ℕ) : R) = 0 := by
        rw [← Nat.cast_add, hsum, Nat.cast_mul, hp0, zero_mul]
      rw [Nat.cast_one] at hcast
      rw [hcast, mul_zero]
