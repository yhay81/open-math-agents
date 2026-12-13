import OMAStatements.S_mo_302596

/-!
Proof for MathOverflow 302596: splitting the finite product over the disjoint prime factors
of `x.num.natAbs` and `x.den` and applying `Nat.factorization_prod_pow_eq_self` cancels
`|(x : ℝ)| = x.num.natAbs / x.den` to `1`.
Credit: @yhay81
-/

namespace OMA.P_mo_302596

private lemma prod_primeFactors_pow_padicValNat (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p : ℝ) ^ (padicValNat p n)) = (n : ℝ) := by
  have hfac := Nat.factorization_prod_pow_eq_self hn
  have hcast : ((n.factorization.prod (fun p k => p ^ k) : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hfac
  rw [← hcast, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_pow, Nat.factorization_def n hprime]

end OMA.P_mo_302596

open OMA.P_mo_302596 in
theorem OMA.solution : type_of% @OMA.S_mo_302596.main := by
  intro x hx
  have hnum0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have hnat0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
  have hden0 : x.den ≠ 0 := x.den_nz
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hdisj : Disjoint x.num.natAbs.primeFactors x.den.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp1
    have hd1 : p ∣ x.num.natAbs := Nat.dvd_of_mem_primeFactors hp1
    have hd2 : p ∣ x.den := Nat.dvd_of_mem_primeFactors hp2
    exact hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hval : ∀ p : ℕ, p.Prime →
      padicValRat p x = (padicValNat p x.num.natAbs : ℤ) - (padicValNat p x.den : ℤ) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hdiv : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hnumQ : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum0
    have hdenQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
    conv_lhs => rw [hdiv]
    rw [padicValRat.div hnumQ hdenQ, padicValRat.of_int, padicValRat.of_nat]
    rfl
  rw [Finset.prod_union hdisj]
  have hprod_num :
      (∏ p ∈ x.num.natAbs.primeFactors, (p : ℝ) ^ (-padicValRat p x)) =
        (x.num.natAbs : ℝ)⁻¹ := by
    rw [← prod_primeFactors_pow_padicValNat x.num.natAbs hnat0, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hndvd : ¬ p ∣ x.den := fun hd =>
      Finset.disjoint_left.mp hdisj hp (Nat.mem_primeFactors.mpr ⟨hprime, hd, hden0⟩)
    have hden_val : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hval p hprime, hden_val, Nat.cast_zero, sub_zero, zpow_neg, zpow_natCast]
  have hprod_den :
      (∏ p ∈ x.den.primeFactors, (p : ℝ) ^ (-padicValRat p x)) = (x.den : ℝ) := by
    rw [← prod_primeFactors_pow_padicValNat x.den hden0]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hndvd : ¬ p ∣ x.num.natAbs := fun hd =>
      Finset.disjoint_right.mp hdisj hp (Nat.mem_primeFactors.mpr ⟨hprime, hd, hnat0⟩)
    have hnum_val : padicValNat p x.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hval p hprime, hnum_val, Nat.cast_zero, zero_sub, neg_neg, zpow_natCast]
  rw [hprod_num, hprod_den]
  have habs : |(x : ℝ)| = (x.num.natAbs : ℝ) / (x.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (x.den : ℝ)) (Nat.cast_pos.mpr x.pos)]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  have hnatR : (x.num.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnat0
  have hdenR : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
  rw [div_eq_mul_inv, mul_assoc, mul_left_comm ((x.den : ℝ)⁻¹), inv_mul_cancel₀ hdenR, mul_one,
    mul_inv_cancel₀ hnatR]
