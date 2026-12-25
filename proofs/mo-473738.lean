import OMAStatements.S_mo_473738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q p hq hp hndvd
    have hnum_nd : ¬ p ∣ q.num.natAbs := fun h => hndvd (dvd_mul_of_dvd_left h _)
    have hden_nd : ¬ p ∣ q.den := fun h => hndvd (dvd_mul_of_dvd_right h _)
    have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hv : padicValRat p q = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd (by simpa [Int.natCast_dvd] using hnum_nd),
        padicValNat.eq_zero_of_not_dvd hden_nd]
      simp
    exact ⟨hv, by rw [hv]; simp⟩
  · intro q hq
    set S := (q.num.natAbs * q.den).primeFactors
    have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
    have hden_pos : 0 < q.den := q.den_pos
    have hnum_ne : q.num.natAbs ≠ 0 := hnum_pos.ne'
    have hden_ne : q.den ≠ 0 := hden_pos.ne'
    have hterm : ∀ p ∈ S,
        (p : ℝ) ^ (-(padicValRat p q : ℤ)) =
        ((p : ℝ) ^ padicValNat p q.den) / ((p : ℝ) ^ padicValNat p q.num.natAbs) := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hpr⟩
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
      rw [padicValRat_def, padicValInt]
      have hneg : -((padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ)) =
          (padicValNat p q.den : ℤ) - (padicValNat p q.num.natAbs : ℤ) := by ring
      rw [hneg, zpow_sub₀ hp_ne, zpow_natCast, zpow_natCast]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hfac_eq : ∀ n : ℕ, n ≠ 0 → ∏ p ∈ n.primeFactors, p ^ padicValNat p n = n := by
      intro n hn
      have hf := Nat.prod_factorization_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization] at hf
      refine (Finset.prod_congr rfl fun p hp => ?_).trans hf
      rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
    have hprod_num : ∏ p ∈ S, (p : ℝ) ^ padicValNat p q.num.natAbs = (q.num.natAbs : ℝ) := by
      have hsub : q.num.natAbs.primeFactors ⊆ S :=
        Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero hnum_ne hden_ne)
      have hnat : ∏ p ∈ S, p ^ padicValNat p q.num.natAbs = q.num.natAbs := by
        rw [← Finset.prod_subset hsub]
        · exact hfac_eq q.num.natAbs hnum_ne
        · intro p hp hnot
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hnd : ¬ p ∣ q.num.natAbs := by
            intro hd
            exact hnot (Nat.mem_primeFactors.mpr ⟨hpr, hd, hnum_ne⟩)
          rw [padicValNat.eq_zero_of_not_dvd hnd, pow_zero]
      exact_mod_cast hnat
    have hprod_den : ∏ p ∈ S, (p : ℝ) ^ padicValNat p q.den = (q.den : ℝ) := by
      have hsub : q.den.primeFactors ⊆ S :=
        Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero hnum_ne hden_ne)
      have hnat : ∏ p ∈ S, p ^ padicValNat p q.den = q.den := by
        rw [← Finset.prod_subset hsub]
        · exact hfac_eq q.den hden_ne
        · intro p hp hnot
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hnd : ¬ p ∣ q.den := by
            intro hd
            exact hnot (Nat.mem_primeFactors.mpr ⟨hpr, hd, hden_ne⟩)
          rw [padicValNat.eq_zero_of_not_dvd hnd, pow_zero]
      exact_mod_cast hnat
    rw [hprod_num, hprod_den]
    have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, abs_div]
      have h1 : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h2 : |(q.den : ℝ)| = (q.den : ℝ) :=
        abs_of_pos (by exact_mod_cast hden_pos)
      rw [h1, h2]
    rw [habs]
    have hnr : (q.num.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnum_ne
    have hdr : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
    field_simp
  · intro p _ x y _ _ hxy
    exact padicValRat.min_le_padicValRat_add hxy
