import OMAStatements.S_mo_263479
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_263479.main := by
  constructor
  · intro lam c S s t Λ hlam hst hΛ
    constructor
    · calc
        ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ t * (c k) ^ 2
          ≤ ∑ k ∈ S.filter (fun k => lam k ≤ Λ),
              (1 + Λ) ^ (t - s) * ((1 + lam k) ^ s * (c k) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkΛ : lam k ≤ Λ := (Finset.mem_filter.mp hk).2
            have hpos : 0 < 1 + lam k := by linarith [hlam k]
            have h1 : (1 + lam k) ^ t = (1 + lam k) ^ (t - s) * (1 + lam k) ^ s := by
              rw [← Real.rpow_add hpos]
              congr 1
              ring
            have h2 : (1 + lam k) ^ (t - s) ≤ (1 + Λ) ^ (t - s) :=
              Real.rpow_le_rpow hpos.le (by linarith) (by linarith)
            rw [h1, mul_assoc]
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 + Λ) ^ (t - s) *
              ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ s * (c k) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (1 + Λ) ^ (t - s) * ∑ k ∈ S, (1 + lam k) ^ s * (c k) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              (fun k _ _ => mul_nonneg (Real.rpow_nonneg (by linarith [hlam k]) _) (sq_nonneg _))
    · intro k₀ hk₀ hlamk₀
      dsimp only
      have hk₀_filt : k₀ ∈ S.filter (fun k => lam k ≤ Λ) :=
        Finset.mem_filter.mpr ⟨hk₀, le_of_eq hlamk₀⟩
      have hlhs : ∑ k ∈ S.filter (fun k => lam k ≤ Λ),
          (1 + lam k) ^ t * (if k = k₀ then (1 : ℝ) else 0) ^ 2 = (1 + Λ) ^ t := by
        rw [Finset.sum_eq_single k₀]
        · simp [hlamk₀]
        · intro k _ hne; simp [hne]
        · intro h; exact absurd hk₀_filt h
      have hrhs : ∑ k ∈ S,
          (1 + lam k) ^ s * (if k = k₀ then (1 : ℝ) else 0) ^ 2 = (1 + Λ) ^ s := by
        rw [Finset.sum_eq_single k₀]
        · simp [hlamk₀]
        · intro k _ hne; simp [hne]
        · intro h; exact absurd hk₀ h
      rw [hlhs, hrhs, ← Real.rpow_add (by linarith : (0 : ℝ) < 1 + Λ)]
      congr 1
      ring
  · intro d p s n hd hp hs hn
    dsimp only
    set t : ℝ := d * (1 / 2 - 1 / p) with ht_def
    have hp_pos : 0 < p := by linarith
    have h1p : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    have ht0 : 0 ≤ t := mul_nonneg hd (by linarith)
    have hts : 0 ≤ t - s := by linarith
    have hn_pos : 0 < n := by linarith
    have h1n2 : 1 + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    have hpow1 : (1 + n ^ 2) ^ (t - s) ≤ (2 * n ^ 2) ^ (t - s) :=
      Real.rpow_le_rpow (by positivity) h1n2 hts
    have hpow2 : ((1 + n ^ 2) ^ (t - s)) ^ (1 / 2 : ℝ) ≤ ((2 * n ^ 2) ^ (t - s)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow1 (by norm_num)
    refine hpow2.trans_eq ?_
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * n ^ 2),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ n ^ 2)]
    have h2exp : (t - s) * (1 / 2 : ℝ) = (t - s) / 2 := by ring
    rw [h2exp]
    congr 1
    rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn_pos.le]
    congr 1
    simp only [Nat.cast_ofNat]
    ring
