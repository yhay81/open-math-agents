import OMAStatements.S_mo_280373
import Mathlib

namespace OMA.P_mo_280373

open OMA.S_mo_280373

lemma choose_even_odd_mod2 (r m : ℕ) : 2 ∣ Nat.choose (2 * r) (2 * m + 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * r) (2 * m)
  -- Use ZMod 2 Lucas via Polynomial (ZMod 2): coeff (2*m+1) of (1+X)^(2*r) = ((1+X)^2)^r = (1+X^2)^r
  have hchar : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * r)) =
      (1 + Polynomial.X ^ 2) ^ r := by
    rw [pow_mul]
    have hsq : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2 = 1 + Polynomial.X ^ 2 := by
      have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from (map_ofNat Polynomial.C 2).symm]
        have : (2 : ZMod 2) = 0 := by decide
        rw [this, map_zero]
      ring_nf; rw [show Polynomial.X * 2 = 2 * Polynomial.X by ring, h2, zero_mul, add_zero]
    rw [hsq]
  have hcoeff1 : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * r)).coeff (2 * m + 1) =
      (Nat.choose (2 * r) (2 * m + 1) : ZMod 2) := by
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  have hcoeff2 : ((1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ r).coeff (2 * m + 1) = 0 := by
    clear hchar hcoeff1 h
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, ← pow_mul,
      Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), zero_mul]
  rw [hchar, hcoeff2] at hcoeff1
  exact (ZMod.natCast_eq_zero_iff _ 2).mp hcoeff1.symm

lemma choose_odd_even_mod2 (r m : ℕ) :
    (Nat.choose (2 * r + 1) (2 * m) : ZMod 2) = (Nat.choose r m : ZMod 2) := by
  have hsq : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2 = 1 + Polynomial.X ^ 2 := by
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from (map_ofNat Polynomial.C 2).symm]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    ring_nf; rw [show Polynomial.X * 2 = 2 * Polynomial.X by ring, h2, zero_mul, add_zero]
  have hchar : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * r + 1)) =
      (1 + Polynomial.X) * (1 + Polynomial.X ^ 2) ^ r := by
    rw [pow_succ', pow_mul, hsq]
  have hL : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * r + 1)).coeff (2 * m) =
      (Nat.choose (2 * r + 1) (2 * m) : ZMod 2) := by
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  have hpow_even : ∀ t : ℕ, ((1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ r).coeff (2 * t) =
      (Nat.choose r t : ZMod 2) := fun t => by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, ← pow_mul,
      Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    by_cases ht : t < r + 1
    · rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi; rw [if_neg (by omega), zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr ht) h
    · rw [Finset.sum_eq_zero]
      · simp [Nat.choose_eq_zero_of_lt (by omega : r < t)]
      · intro i hi; rw [Finset.mem_range] at hi; rw [if_neg (by omega), zero_mul]
  have hpow_odd : ∀ t : ℕ, ((1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ r).coeff (2 * t + 1) = 0 := fun t => by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, ← pow_mul,
      Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), zero_mul]
  have hR : ((1 + Polynomial.X) * (1 + Polynomial.X ^ 2) ^ r).coeff (2 * m) =
      (Nat.choose r m : ZMod 2) := by
    rw [add_mul, one_mul, Polynomial.coeff_add]
    cases m with
    | zero =>
      rw [mul_zero, Polynomial.coeff_X_mul_zero, add_zero]
      exact hpow_even 0
    | succ m' =>
      have heq : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
      rw [heq, Polynomial.coeff_X_mul, hpow_odd m', add_zero, ← heq, hpow_even (m' + 1)]
  rw [hchar, hR] at hL
  exact hL.symm

lemma hopf_cycle (k j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < 2 ^ k) :
    2 ∣ Nat.choose (2 ^ k - 1 - j) j := by
  induction k generalizing j with
  | zero => simp at hj2; omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_cases hodd : j % 2 = 1
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have ha_eq : 2 ^ (k + 1) - 1 - j = 2 * (2 ^ k - 1 - j / 2) := by omega
      rw [ha_eq, hj_eq]
      exact choose_even_odd_mod2 _ _
    · have hj_eq : j = 2 * (j / 2) := by omega
      have ha_eq : 2 ^ (k + 1) - 1 - j = 2 * (2 ^ k - 1 - j / 2) + 1 := by omega
      have hz := choose_odd_even_mod2 (2 ^ k - 1 - j / 2) (j / 2)
      rw [← ha_eq, ← hj_eq] at hz
      have hih := ih (j / 2) (by omega) (by omega)
      have hz0 : (Nat.choose (2 ^ k - 1 - j / 2) (j / 2) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 2).mpr hih
      rw [hz0] at hz
      exact (ZMod.natCast_eq_zero_iff _ 2).mp hz

end OMA.P_mo_280373

open OMA.P_mo_280373 OMA.S_mo_280373 in
theorem OMA.solution : type_of% @OMA.S_mo_280373.main := by
  intro k b n w
  refine ⟨fun h1 h2 => hopf_cycle k (b + 1) h1 h2,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    fun hn => by interval_cases n <;> decide,
    ?_,
    ⟨by simp [inUnstable], by simp [isAdmissible], by simp [inUnstable], by simp [isAdmissible]⟩⟩
  intro hw
  unfold diffGen at hw
  simp only [List.mem_filterMap, List.mem_range] at hw
  rcases hw with ⟨b', hb', hsome⟩
  split_ifs at hsome with hmod
  simp only [Option.some.injEq] at hsome
  subst hsome
  refine ⟨by omega, ?_, rfl⟩
  unfold monoStem
  simp only [List.sum_cons, List.sum_nil, add_zero]
  omega
