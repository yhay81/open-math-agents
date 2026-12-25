import OMAStatements.S_mo_410320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410320.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ A B x
    unfold OMA.S_mo_410320.weierstrassDiscFactor
    ring
  · intro R _ A B x y x2 hy h2
    refine ⟨(3 * x ^ 2 + 4 * A) * (4 * (x2 + 2 * x)) - 27 * (x ^ 3 + A * x - B), ?_⟩
    unfold OMA.S_mo_410320.weierstrassDiscFactor
    linear_combination -(3 * x ^ 2 + 4 * A) * h2 + 27 * (x ^ 3 + A * x - B) * hy
  · intro A B r hr
    have hden_eq : r.den = 1 := by
      have hnum : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
      have hq : (r.num ^ 3 + A * r.num * (r.den : ℤ) ^ 2 + B * (r.den : ℤ) ^ 3 : ℤ) = 0 := by
        have : ((r.num ^ 3 + A * r.num * (r.den : ℤ) ^ 2 + B * (r.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
          push_cast
          have hr_eq : (r.num : ℚ) = r * r.den := hnum
          rw [hr_eq]
          have hd3 : (r.den : ℚ) ^ 3 * (r ^ 3 + (A : ℚ) * r + (B : ℚ)) = 0 := by
            rw [hr, mul_zero]
          linear_combination hd3
        exact_mod_cast this
      have hdvd : (r.den : ℤ) ∣ r.num ^ 3 :=
        ⟨-(A * r.num * r.den + B * r.den ^ 2), by linear_combination hq⟩
      have hnat : r.den ∣ r.num.natAbs ^ 3 := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa [Int.natAbs_pow] using this
      exact Nat.eq_one_of_dvd_one (by
        have hc : r.den.Coprime (r.num.natAbs ^ 3) := r.reduced.symm.pow_right 3
        exact hc.dvd_of_dvd_mul_right (by simpa using hnat))
    refine ⟨r.num, ?_⟩
    exact ((Rat.den_eq_one_iff r).mp hden_eq).symm
  · intro A B xNum xDen yNum yDen hxpos hypos hgx hgy heq
    have hcx : IsCoprime xDen (xNum ^ 3 + A * xNum * xDen ^ 2 + B * xDen ^ 3) := by
      have h1 : IsCoprime xDen xNum := (Int.isCoprime_iff_gcd_eq_one.mpr hgx).symm
      have h3 : IsCoprime xDen (xNum ^ 3) := h1.pow_right
      obtain ⟨u, v, huv⟩ := h3
      exact ⟨u - v * (A * xNum * xDen + B * xDen ^ 2), v, by linear_combination huv⟩
    have hcy : IsCoprime (yDen ^ 2) (yNum ^ 2) :=
      ((Int.isCoprime_iff_gcd_eq_one.mpr hgy).symm.pow_left).pow_right
    have hd1 : xDen ^ 3 ∣ yDen ^ 2 := by
      have hd : xDen ^ 3 ∣ (xNum ^ 3 + A * xNum * xDen ^ 2 + B * xDen ^ 3) * yDen ^ 2 :=
        ⟨yNum ^ 2, by rw [heq]; ring⟩
      exact hcx.pow_left.dvd_of_dvd_mul_left hd
    have hd2 : yDen ^ 2 ∣ xDen ^ 3 := by
      have hd : yDen ^ 2 ∣ yNum ^ 2 * xDen ^ 3 :=
        ⟨xNum ^ 3 + A * xNum * xDen ^ 2 + B * xDen ^ 3, by rw [← heq]; ring⟩
      exact hcy.dvd_of_dvd_mul_left hd
    exact le_antisymm (Int.le_of_dvd (pow_pos hypos 2) hd1)
      (Int.le_of_dvd (pow_pos hxpos 3) hd2)
