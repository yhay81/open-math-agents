import OMAStatements.S_mo_384675
import Mathlib

namespace OMA.P_mo_384675

open OMA.S_mo_384675

lemma tentBump_eq_zero_of_ne (i j : ℕ) (hne : i ≠ j) :
    tentBump j ((i : ℝ) + 1 / 2) = 0 := by
  unfold tentBump
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hne
    have h2 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr this)
    exact_mod_cast h2
  have hsub : (i : ℝ) + 1 / 2 - ((j : ℝ) + 1 / 2) = (i : ℝ) - (j : ℝ) := by ring
  rw [hsub]
  exact max_eq_left (by linarith)

end OMA.P_mo_384675

open OMA.P_mo_384675 OMA.S_mo_384675 in
theorem OMA.solution : type_of% @OMA.S_mo_384675.main := by
  intro n k g₁ g₂ g₃ u v a b c d z
  refine ⟨⟨⟨1, by norm_num, fun _ _ => by simp⟩, ?_, ?_⟩, ?_, ?_,
    ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s⁻¹, inv_pos.mpr hs, fun x y => ?_⟩
    rw [h x y, inv_mul_cancel_left₀ (ne_of_gt hs)]
  · rintro ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
    refine ⟨t * s, mul_pos ht hs, fun x y => ?_⟩
    rw [h2 x y, h1 x y, mul_assoc]
  · rintro ⟨s, hs, h⟩
    refine ⟨?_, ?_⟩
    · rw [h u v]; constructor <;> intro hz
      · rw [hz, mul_zero]
      · exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hs)
    · intro hu hv
      rw [h u v, h u u, h v v]
      have hsq : Real.sqrt (s * g₁ u u * (s * g₁ v v)) = s * Real.sqrt (g₁ u u * g₁ v v) := by
        rw [show s * g₁ u u * (s * g₁ v v) = s ^ 2 * (g₁ u u * g₁ v v) by ring,
          Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs)]
      rw [hsq, mul_div_mul_left _ _ (ne_of_gt hs)]
  · intro hdet hden
    constructor
    · have hnum : HasDerivAt (fun w : ℂ => a * w + b) a z := by
        simpa using ((hasDerivAt_id z).const_mul a).add_const b
      have hden' : HasDerivAt (fun w : ℂ => c * w + d) c z := by
        simpa using ((hasDerivAt_id z).const_mul c).add_const d
      have hq := hnum.div hden' hden
      have hval : (a * (c * z + d) - (a * z + b) * c) / (c * z + d) ^ 2 = 1 / (c * z + d) ^ 2 := by
        congr 1; linear_combination hdet
      rwa [hval] at hq
    · have hne : (1 / (c * z + d) ^ 2 : ℂ) ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 2 hden)
      positivity
  · intro hn
    unfold weylDim
    have hprod : 12 ≤ n * (n + 1) * (n + 2) * (n - 3) := by
      have h1 : 4 ≤ n := hn
      have h2 : 5 ≤ n + 1 := by omega
      have h3 : 6 ≤ n + 2 := by omega
      have h4 : 1 ≤ n - 3 := by omega
      nlinarith [Nat.mul_le_mul h1 h2, Nat.mul_le_mul h3 h4]
    exact Nat.div_pos hprod (by norm_num)
  · intro hn
    unfold riemDim ricDim weylDim
    have h12 : 12 ∣ n ^ 2 * (n ^ 2 - 1) := by
      have h4 : 4 ∣ n ^ 2 * (n ^ 2 - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨m ^ 2, by ring⟩ _
        · have : (2 * m + 1) ^ 2 - 1 = 4 * m * (m + 1) := by
            have hge : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
            zify [hge]; ring
          rw [this]; exact dvd_mul_of_dvd_right ⟨m * (m + 1), by ring⟩ _
      have h3 : 3 ∣ n ^ 2 * (n ^ 2 - 1) := by
        have hmod := Nat.div_add_mod n 3
        set q := n / 3; set r := n % 3
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr with hr | hr | hr
        · rw [hr, add_zero] at hmod; rw [← hmod]
          exact dvd_mul_of_dvd_left ⟨3 * q ^ 2, by ring⟩ _
        · rw [hr] at hmod; rw [← hmod]
          have : (3 * q + 1) ^ 2 - 1 = 3 * (3 * q ^ 2 + 2 * q) := by
            have hge : 1 ≤ (3 * q + 1) ^ 2 := by nlinarith
            zify [hge]; ring
          rw [this]; exact dvd_mul_of_dvd_right ⟨3 * q ^ 2 + 2 * q, rfl⟩ _
        · rw [hr] at hmod; rw [← hmod]
          have : (3 * q + 2) ^ 2 - 1 = 3 * (3 * q ^ 2 + 4 * q + 1) := by
            have hge : 1 ≤ (3 * q + 2) ^ 2 := by nlinarith
            zify [hge]; ring
          rw [this]; exact dvd_mul_of_dvd_right ⟨3 * q ^ 2 + 4 * q + 1, rfl⟩ _
      exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h3)
    have h2 : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hw : 12 ∣ n * (n + 1) * (n + 2) * (n - 3) := by
      have h1 := Nat.mul_div_cancel' h12
      have h2' := Nat.mul_div_cancel' h2
      have hdiff : n * (n + 1) * (n + 2) * (n - 3) + 6 * (n * (n + 1)) = n ^ 2 * (n ^ 2 - 1) := by
        zify [hn, show 1 ≤ n ^ 2 by nlinarith]; ring
      have : 12 ∣ 6 * (n * (n + 1)) := by
        rcases h2 with ⟨m, hm⟩; exact ⟨m, by rw [hm]; ring⟩
      exact (Nat.dvd_add_left this).mp (hdiff.symm ▸ h12)
    have ha := Nat.mul_div_cancel' h12
    have hb := Nat.mul_div_cancel' h2
    have hc := Nat.mul_div_cancel' hw
    have hdiff : n * (n + 1) * (n + 2) * (n - 3) + 6 * (n * (n + 1)) = n ^ 2 * (n ^ 2 - 1) := by
      zify [hn, show 1 ≤ n ^ 2 by nlinarith]; ring
    omega
  · intro j
    refine ⟨by unfold tentBump; fun_prop, ?_, ?_⟩
    · intro x hx
      unfold tentBump
      have hle : ¬ ((j : ℝ) < x ∧ x < (j : ℝ) + 1) := hx
      have hdist : 1 / 2 ≤ |x - ((j : ℝ) + 1 / 2)| := by
        rw [le_abs]
        by_cases h : x ≤ (j : ℝ)
        · right; linarith
        · left; push_neg at h
          have : (j : ℝ) + 1 ≤ x := by by_contra hlt; push_neg at hlt; exact hle ⟨h, hlt⟩
          linarith
      exact max_eq_left (by linarith)
    · unfold tentBump; norm_num
  · rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hev := congrFun hf ((i.val : ℝ) + 1 / 2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single i] at hev
    · have h1 : tentBump i.val ((i.val : ℝ) + 1 / 2) = 1 := by unfold tentBump; norm_num
      rwa [h1, mul_one] at hev
    · intro j _ hji
      rw [tentBump_eq_zero_of_ne i.val j.val (fun h => hji (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
