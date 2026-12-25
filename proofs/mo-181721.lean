import OMAStatements.S_mo_181721
import Mathlib

namespace OMA.P_mo_181721

open OMA.S_mo_181721

lemma divDiff_monomial {R : Type u} [CommRing R] (m n : ℕ) (r : R) :
    divDiff m (Polynomial.monomial n r) = (r * (Nat.choose n m : R)) • (Polynomial.X : Polynomial R) ^ (n - m) := by
  change (Polynomial.monomial n r).support.sum
    (fun k => ((Polynomial.monomial n r).coeff k * (Nat.choose k m : R)) • (Polynomial.X : Polynomial R) ^ (k - m)) = _
  rw [Finset.sum_subset (Polynomial.support_monomial' n r)]
  · simp [Polynomial.coeff_monomial]
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk, zero_mul, zero_smul]

lemma divDiff_X_pow {R : Type u} [CommRing R] (m n : ℕ) :
    divDiff m (Polynomial.X ^ n : Polynomial R) = (Nat.choose n m : R) • Polynomial.X ^ (n - m) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, divDiff_monomial, one_mul]

lemma choose_mul_choose_eq (n i j : ℕ) :
    Nat.choose n i * Nat.choose (n - i) j = Nat.choose (i + j) i * Nat.choose n (i + j) := by
  have h := Nat.choose_mul (n := n) (k := i + j) (s := i) (Nat.le_add_right i j)
  simp only [Nat.add_sub_cancel_left] at h
  linarith

lemma divDiff_comp {R : Type u} [CommRing R] (i j : ℕ) (g : Polynomial R) :
    divDiff j (divDiff i g) = (Nat.choose (i + j) i : R) • divDiff (i + j) g := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq, smul_add]
  | monomial n r =>
    simp only [divDiff_monomial, map_smul, divDiff_X_pow, smul_smul]
    rw [show (n - i) - j = n - (i + j) by omega]
    congr 1
    have hbin : ((Nat.choose n i * Nat.choose (n - i) j : ℕ) : R) =
        ((Nat.choose (i + j) i * Nat.choose n (i + j) : ℕ) : R) :=
      congr_arg Nat.cast (choose_mul_choose_eq n i j)
    push_cast at hbin
    linear_combination r * hbin

lemma divDiff_zero {R : Type u} [CommRing R] (g : Polynomial R) :
    divDiff 0 g = g := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial n r =>
    rw [divDiff_monomial, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
      Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]

lemma divDiff_one {R : Type u} [CommRing R] (g : Polynomial R) :
    divDiff 1 g = Polynomial.derivative g := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial n r =>
    rw [divDiff_monomial, Polynomial.derivative_monomial, Nat.choose_one_right,
      Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]

lemma deriv_iter_eq_fac_divDiff {R : Type u} [CommRing R] (m : ℕ) (g : Polynomial R) :
    Polynomial.derivative^[m] g = (m.factorial : R) • divDiff m g := by
  induction m generalizing g with
  | zero => simp [divDiff_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← divDiff_one, map_smul, divDiff_comp,
      smul_smul, Nat.choose_succ_self_right, show (m.factorial : R) * ((m + 1 : ℕ) : R) = ((m + 1).factorial : R) by
        rw [Nat.factorial_succ]; push_cast; ring]

end OMA.P_mo_181721

open OMA.P_mo_181721 OMA.S_mo_181721 in
theorem OMA.solution : type_of% @OMA.S_mo_181721.main := by
  intro p hp f R _ g i j
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, divDiff_zero g, divDiff_one g, ?_, divDiff_comp i j g⟩
  · rw [Polynomial.derivative_X_pow]
    have : (p : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
    rw [this, map_zero, zero_mul]
  · rw [deriv_iter_eq_fac_divDiff]
    have hdvd : p ∣ p.factorial := Nat.dvd_factorial hp.pos (le_refl p)
    have hz : (p.factorial : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [hz, zero_smul]
  · refine ⟨?_, one_ne_zero⟩
    rw [divDiff_X_pow, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_smul]
