import OMAStatements.S_mo_485609
import Mathlib.Tactic.Linarith

open OMA.S_mo_485609

private lemma smoothConst_nonneg (p : ℝ) : 0 ≤ smoothConst p := by
  dsimp only [smoothConst]
  split_ifs with hp
  · norm_num
  · have hp_pos : 0 < p := not_le.mp hp
    positivity

private lemma rpow_mul_exp_neg_le {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    r ^ p * Real.exp (-r) ≤ smoothConst p := by
  dsimp only [smoothConst]
  split_ifs with hp0
  · have hpeq : p = 0 := le_antisymm hp0 hp
    rw [hpeq, Real.rpow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hp_pos : 0 < p := not_le.mp hp0
    have h1 : r / p ≤ Real.exp (r / p - 1) := by
      have h := Real.add_one_le_exp (r / p - 1)
      linarith
    have h2 : (r / p) ^ p ≤ (Real.exp (r / p - 1)) ^ p :=
      Real.rpow_le_rpow (by positivity) h1 hp
    have hexp_pow : (Real.exp (r / p - 1)) ^ p = Real.exp r * (Real.exp 1) ^ (-p) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      have hp_ne : p ≠ 0 := ne_of_gt hp_pos
      field_simp [hp_ne]
      ring
    rw [Real.div_rpow (le_of_lt hr) (le_of_lt hp_pos), hexp_pow] at h2
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (le_of_lt hp_pos) p))
      (le_of_lt (Real.exp_pos (-r)))
    have hL : p ^ p * (r ^ p / p ^ p) * Real.exp (-r) = r ^ p * Real.exp (-r) := by
      have hp_ne : p ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp_pos p)
      rw [mul_div_cancel₀ _ hp_ne]
    have hR : p ^ p * (Real.exp r * (Real.exp 1) ^ (-p)) * Real.exp (-r) =
        (p / Real.exp 1) ^ p := by
      rw [Real.div_rpow (le_of_lt hp_pos) (le_of_lt (Real.exp_pos 1)),
        Real.rpow_neg (le_of_lt (Real.exp_pos 1)), div_eq_mul_inv]
      calc
        p ^ p * (Real.exp r * ((Real.exp 1) ^ p)⁻¹) * Real.exp (-r)
          = p ^ p * ((Real.exp 1) ^ p)⁻¹ * (Real.exp r * Real.exp (-r)) := by ring
        _ = p ^ p * ((Real.exp 1) ^ p)⁻¹ * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = p ^ p * ((Real.exp 1) ^ p)⁻¹ := mul_one _
    linarith

private lemma scaleNorm_mul_le {N : ℕ} (lam u m : Fin N → ℝ) {α β M : ℝ}
    (hlam : ∀ k, 1 ≤ lam k) (hM : 0 ≤ M)
    (hmode : ∀ k, (lam k) ^ β * |m k| ≤ M * (lam k) ^ α) :
    scaleNorm lam β (fun k => m k * u k) ≤ M * scaleNorm lam α u := by
  dsimp only [scaleNorm]
  have hsum_le :
      ∑ k : Fin N, (lam k) ^ (2 * β) * (m k * u k) ^ 2 ≤
        M ^ 2 * ∑ k : Fin N, (lam k) ^ (2 * α) * (u k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlam_pos : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam k)
    have hlam_nonneg : 0 ≤ lam k := le_of_lt hlam_pos
    have hsq : ((lam k) ^ β * |m k|) ^ 2 ≤ (M * (lam k) ^ α) ^ 2 := by
      have hL : 0 ≤ (lam k) ^ β * |m k| := mul_nonneg (Real.rpow_nonneg hlam_nonneg β) (abs_nonneg _)
      have hR : 0 ≤ M * (lam k) ^ α := mul_nonneg hM (Real.rpow_nonneg hlam_nonneg α)
      nlinarith [hmode k]
    have hβ2 : ((lam k) ^ β) ^ 2 = (lam k) ^ (2 * β) := by
      rw [← Real.rpow_natCast ((lam k) ^ β) 2, ← Real.rpow_mul hlam_nonneg]
      congr 1; push_cast; ring
    have hα2 : ((lam k) ^ α) ^ 2 = (lam k) ^ (2 * α) := by
      rw [← Real.rpow_natCast ((lam k) ^ α) 2, ← Real.rpow_mul hlam_nonneg]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, sq_abs, hβ2, hα2] at hsq
    calc
      (lam k) ^ (2 * β) * (m k * u k) ^ 2
        = ((lam k) ^ (2 * β) * (m k) ^ 2) * (u k) ^ 2 := by ring
      _ ≤ (M ^ 2 * (lam k) ^ (2 * α)) * (u k) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = M ^ 2 * ((lam k) ^ (2 * α) * (u k) ^ 2) := by ring
  calc
    Real.sqrt (∑ k : Fin N, (lam k) ^ (2 * β) * (m k * u k) ^ 2)
      ≤ Real.sqrt (M ^ 2 * ∑ k : Fin N, (lam k) ^ (2 * α) * (u k) ^ 2) :=
        Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (M ^ 2) * Real.sqrt (∑ k : Fin N, (lam k) ^ (2 * α) * (u k) ^ 2) :=
        Real.sqrt_mul (sq_nonneg M) _
    _ = M * Real.sqrt (∑ k : Fin N, (lam k) ^ (2 * α) * (u k) ^ 2) := by
        rw [Real.sqrt_sq hM]

theorem OMA.solution : type_of% @OMA.S_mo_485609.main := by
  intro N lam u θ α β hlam hθ hα hβ
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  refine ⟨?_, ?_, ?_⟩
  · refine scaleNorm_mul_le lam u (fun k => Real.exp (-(lam k / θ))) hlam
      (mul_nonneg (smoothConst_nonneg _) (Real.rpow_nonneg (le_of_lt hθ_pos) _)) fun k => ?_
    have hlam_pos : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam k)
    rw [abs_of_pos (Real.exp_pos _)]
    by_cases hba : β ≤ α
    · have hmax : max (β - α) 0 = 0 := max_eq_right (sub_nonpos.mpr hba)
      have hC : smoothConst (β - α) = 1 := if_pos (sub_nonpos.mpr hba)
      rw [hmax, hC, Real.rpow_zero, mul_one, one_mul]
      have hlam_le : (lam k) ^ β ≤ (lam k) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (hlam k) hba
      have hexp_le : Real.exp (-(lam k / θ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [div_pos hlam_pos hθ_pos])
      calc
        (lam k) ^ β * Real.exp (-(lam k / θ)) ≤ (lam k) ^ β * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (le_of_lt hlam_pos) _)
        _ = (lam k) ^ β := mul_one _
        _ ≤ (lam k) ^ α := hlam_le
    · have hba_pos : 0 < β - α := sub_pos.mpr (not_le.mp hba)
      have hmax : max (β - α) 0 = β - α := max_eq_left (le_of_lt hba_pos)
      rw [hmax]
      have hr : 0 < lam k / θ := div_pos hlam_pos hθ_pos
      have hsc := rpow_mul_exp_neg_le (le_of_lt hba_pos) hr
      have hfactor : (lam k) ^ β * Real.exp (-(lam k / θ)) =
          ((lam k / θ) ^ (β - α) * Real.exp (-(lam k / θ))) * (θ ^ (β - α) * (lam k) ^ α) := by
        rw [Real.div_rpow (le_of_lt hlam_pos) (le_of_lt hθ_pos)]
        have hθp_ne : θ ^ (β - α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hθ_pos _)
        have hlam_eq : (lam k) ^ (β - α) * (lam k) ^ α = (lam k) ^ β := by
          rw [← Real.rpow_add hlam_pos, sub_add_cancel]
        calc
          (lam k) ^ β * Real.exp (-(lam k / θ))
            = ((lam k) ^ (β - α) * (lam k) ^ α) * Real.exp (-(lam k / θ)) := by rw [hlam_eq]
          _ = ((lam k) ^ (β - α) / θ ^ (β - α) * Real.exp (-(lam k / θ))) *
              (θ ^ (β - α) * (lam k) ^ α) := by
            field_simp [hθp_ne]
      rw [hfactor]
      have hnonneg : 0 ≤ θ ^ (β - α) * (lam k) ^ α :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt hθ_pos) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
      calc
        ((lam k / θ) ^ (β - α) * Real.exp (-(lam k / θ))) * (θ ^ (β - α) * (lam k) ^ α)
          ≤ smoothConst (β - α) * (θ ^ (β - α) * (lam k) ^ α) :=
            mul_le_mul_of_nonneg_right hsc hnonneg
        _ = smoothConst (β - α) * θ ^ (β - α) * (lam k) ^ α := by ring
  · intro hβα hdiff1
    have hfun : (fun k => Real.exp (-(lam k / θ)) * u k - u k) =
        fun k => (Real.exp (-(lam k / θ)) - 1) * u k := by
      ext k; ring
    rw [hfun]
    refine scaleNorm_mul_le lam u (fun k => Real.exp (-(lam k / θ)) - 1) hlam
      (Real.rpow_nonneg (le_of_lt hθ_pos) _) fun k => ?_
    have hlam_pos : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam k)
    have hr : 0 < lam k / θ := div_pos hlam_pos hθ_pos
    have hexp_le1 : Real.exp (-(lam k / θ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le1), neg_sub]
    have h1 : 1 - Real.exp (-(lam k / θ)) ≤ (lam k / θ) ^ (α - β) := by
      have hle_r : 1 - Real.exp (-(lam k / θ)) ≤ lam k / θ := by
        linarith [Real.add_one_le_exp (-(lam k / θ))]
      have hle_1 : 1 - Real.exp (-(lam k / θ)) ≤ 1 := by
        linarith [Real.exp_pos (-(lam k / θ))]
      by_cases hr1 : lam k / θ ≤ 1
      · calc
          1 - Real.exp (-(lam k / θ)) ≤ lam k / θ := hle_r
          _ = (lam k / θ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (lam k / θ) ^ (α - β) :=
            Real.rpow_le_rpow_of_exponent_ge hr hr1 hdiff1
      · have hr_ge1 : 1 ≤ lam k / θ := le_of_lt (not_le.mp hr1)
        exact le_trans hle_1 (Real.one_le_rpow hr_ge1 (sub_nonneg.mpr hβα))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hlam_pos) β)
    have hR : (lam k) ^ β * (lam k / θ) ^ (α - β) = θ ^ (β - α) * (lam k) ^ α := by
      rw [Real.div_rpow (le_of_lt hlam_pos) (le_of_lt hθ_pos),
        show β - α = -(α - β) by ring, Real.rpow_neg (le_of_lt hθ_pos), div_eq_mul_inv]
      have hlam_eq : (lam k) ^ β * (lam k) ^ (α - β) = (lam k) ^ α := by
        rw [← Real.rpow_add hlam_pos, add_sub_cancel]
      calc
        (lam k) ^ β * ((lam k) ^ (α - β) * (θ ^ (α - β))⁻¹)
          = (θ ^ (α - β))⁻¹ * ((lam k) ^ β * (lam k) ^ (α - β)) := by ring
        _ = (θ ^ (α - β))⁻¹ * (lam k) ^ α := by rw [hlam_eq]
    rwa [hR] at hmul
  · intro hba1
    refine scaleNorm_mul_le lam u (fun k => (lam k / θ ^ 2) * Real.exp (-(lam k / θ))) hlam
      (mul_nonneg (smoothConst_nonneg _) (Real.rpow_nonneg (le_of_lt hθ_pos) _)) fun k => ?_
    have hlam_pos : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam k)
    have hr : 0 < lam k / θ := div_pos hlam_pos hθ_pos
    have hpos_m : 0 < (lam k / θ ^ 2) * Real.exp (-(lam k / θ)) := by positivity
    rw [abs_of_pos hpos_m]
    have hsc := rpow_mul_exp_neg_le hba1 hr
    have hfactor :
        (lam k) ^ β * ((lam k / θ ^ 2) * Real.exp (-(lam k / θ))) =
          ((lam k / θ) ^ (β - α + 1) * Real.exp (-(lam k / θ))) *
            (θ ^ (β - α - 1) * (lam k) ^ α) := by
      rw [Real.div_rpow (le_of_lt hlam_pos) (le_of_lt hθ_pos)]
      have hlam_eq : (lam k) ^ (β - α + 1) * (lam k) ^ α = (lam k) ^ β * lam k := by
        rw [← Real.rpow_add hlam_pos, show β - α + 1 + α = β + 1 by ring,
          Real.rpow_add hlam_pos, Real.rpow_one]
      have hθ_eq : θ ^ (β - α - 1) / θ ^ (β - α + 1) = (θ ^ 2)⁻¹ := by
        rw [← Real.rpow_sub hθ_pos, show β - α - 1 - (β - α + 1) = -(2 : ℝ) by ring,
          Real.rpow_neg (le_of_lt hθ_pos), Real.rpow_two]
      calc
        (lam k) ^ β * ((lam k / θ ^ 2) * Real.exp (-(lam k / θ)))
          = ((lam k) ^ β * lam k) * (θ ^ 2)⁻¹ * Real.exp (-(lam k / θ)) := by
            rw [div_eq_mul_inv]; ring
        _ = ((lam k) ^ (β - α + 1) * (lam k) ^ α) * (θ ^ (β - α - 1) / θ ^ (β - α + 1)) *
            Real.exp (-(lam k / θ)) := by rw [hlam_eq, hθ_eq]
        _ = ((lam k) ^ (β - α + 1) / θ ^ (β - α + 1) * Real.exp (-(lam k / θ))) *
            (θ ^ (β - α - 1) * (lam k) ^ α) := by ring
    rw [hfactor]
    have hnonneg : 0 ≤ θ ^ (β - α - 1) * (lam k) ^ α :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hθ_pos) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
    calc
      ((lam k / θ) ^ (β - α + 1) * Real.exp (-(lam k / θ))) * (θ ^ (β - α - 1) * (lam k) ^ α)
        ≤ smoothConst (β - α + 1) * (θ ^ (β - α - 1) * (lam k) ^ α) :=
          mul_le_mul_of_nonneg_right hsc hnonneg
      _ = smoothConst (β - α + 1) * θ ^ (β - α - 1) * (lam k) ^ α := by ring
