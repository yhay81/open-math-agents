import OMAStatements.S_mo_304154
import Mathlib

namespace OMA.P_mo_304154

open OMA.S_mo_304154

end OMA.P_mo_304154

open OMA.P_mo_304154 OMA.S_mo_304154 in
theorem OMA.solution : type_of% @OMA.S_mo_304154.main := by
  intro p hp hprime F _ _ _ x y k α r m n X D₁ D₂ pt d
  haveI : Fact p.Prime := ⟨hprime⟩
  refine ⟨⟨frobenius_def p x, fun h => ?_, ?_⟩, ?_, ⟨map_add _ _ _, by change (Finsupp.single pt d).sum (fun _ m => m) = d; simp, fun h1 h2 => by rw [map_sub, h1, h2, sub_zero]⟩⟩
  · exact (frobenius_inj F p) h
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]
  · intro hα0 hα1 hr0 hr1
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogα : Real.log α < 0 := Real.log_neg hα0 hα1
    have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
    refine ⟨by simp [frobRad], ?_, ?_, ?_, ?_⟩
    · unfold frobRad
      rw [← Real.rpow_mul (le_of_lt hr0), mul_comm ((p : ℝ) ^ n), ← zpow_add₀ (ne_of_gt hp0)]
    · intro hmn
      unfold frobRad
      have hpow : (p : ℝ) ^ m < (p : ℝ) ^ n := zpow_lt_zpow_right₀ hpR hmn
      exact Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hpow
    · constructor
      · intro heq
        unfold frobRad at heq
        have h := congr_arg Real.log heq
        rw [Real.log_rpow hr0] at h
        have h1 : (p : ℝ) ^ n = 1 := mul_right_cancel₀ (ne_of_lt hlogr) (by linarith)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (p : ℝ) ^ n < (p : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ hpR hlt
          simp at this; linarith
        · have : (p : ℝ) ^ (0 : ℤ) < (p : ℝ) ^ n := zpow_lt_zpow_right₀ hpR hgt
          simp at this; linarith
      · rintro rfl; simp [frobRad]
    · set c : ℝ := (-Real.log α) / (-Real.log r)
      have hc0 : 0 < c := div_pos (by linarith) (by linarith)
      set j0 : ℤ := ⌈Real.log c / Real.log (p : ℝ)⌉
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
      have hiff : ∀ j : ℤ, (α ^ p < frobRad p j r ∧ frobRad p j r ≤ α) ↔
          (Real.log c / Real.log (p : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) < Real.log c / Real.log (p : ℝ) + 1) := by
        intro j
        have hf0 : 0 < frobRad p j r := Real.rpow_pos_of_pos hr0 _
        have hαp0 : 0 < α ^ p := pow_pos hα0 p
        rw [← Real.log_lt_log_iff hαp0 hf0, ← Real.log_le_log_iff hf0 hα0]
        unfold frobRad
        rw [Real.log_pow, Real.log_rpow hr0]
        have hc_eq : Real.log α = -c * (-Real.log r) := by
          simp only [c]; field_simp [ne_of_lt hlogr]
        have hpos_r : 0 < -Real.log r := by linarith
        have h1 : (p : ℝ) * Real.log α < (p : ℝ) ^ j * Real.log r ↔ (p : ℝ) ^ j < (p : ℝ) * c := by
          constructor <;> intro hh <;> nlinarith
        have h2 : (p : ℝ) ^ j * Real.log r ≤ Real.log α ↔ c ≤ (p : ℝ) ^ j := by
          constructor <;> intro hh <;> nlinarith
        rw [h1, h2, and_comm]
        have hlogj : Real.log ((p : ℝ) ^ j) = (j : ℝ) * Real.log (p : ℝ) := Real.log_zpow (p : ℝ) j
        have h3 : c ≤ (p : ℝ) ^ j ↔ Real.log c / Real.log (p : ℝ) ≤ (j : ℝ) := by
          rw [← Real.log_le_log_iff hc0 (zpow_pos hp0 j), hlogj, div_le_iff₀ hlogp]
        have h4 : (p : ℝ) ^ j < (p : ℝ) * c ↔ (j : ℝ) < Real.log c / Real.log (p : ℝ) + 1 := by
          rw [← Real.log_lt_log_iff (zpow_pos hp0 j) (mul_pos hp0 hc0), hlogj,
            Real.log_mul (ne_of_gt hp0) (ne_of_gt hc0)]
          constructor <;> intro hh
          · have h1 : (j : ℝ) - 1 < Real.log c / Real.log (p : ℝ) :=
              (lt_div_iff₀ hlogp).mpr (by linarith)
            linarith
          · have h1 : ((j : ℝ) - 1) * Real.log (p : ℝ) < Real.log c :=
              (lt_div_iff₀ hlogp).mp (by linarith)
            linarith
        rw [h3, h4]
      refine ⟨j0, (hiff j0).mpr ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩, fun j hj => ?_⟩
      have hbounds := (hiff j).mp hj
      have hge : j0 ≤ j := Int.ceil_le.mpr hbounds.1
      have hlt : j < j0 + 1 := by
        have hR : (j : ℝ) < (j0 : ℝ) + 1 := by
          linarith [Int.le_ceil (Real.log c / Real.log (p : ℝ)), hbounds.2]
        exact_mod_cast hR
      omega
