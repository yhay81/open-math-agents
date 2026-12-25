import OMAStatements.S_mo_226516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226516.main := by
  refine ⟨?_, by decide, ?_⟩
  · intro d hd
    have hdiv : Nat.gcd 3 d = 1 ∨ Nat.gcd 3 d = 3 := by
      have hle : Nat.gcd 3 d ≤ 3 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left 3 d)
      have hpos : 0 < Nat.gcd 3 d := Nat.gcd_pos_of_pos_left d (by omega)
      have hdv : Nat.gcd 3 d ∣ 3 := Nat.gcd_dvd_left 3 d
      interval_cases Nat.gcd 3 d <;> omega
    rcases hdiv with h1 | h3
    · exact ⟨d - 1, by rw [h1]; omega⟩
    · exact ⟨d - 2, by
        have hd3 : 3 ∣ d := h3 ▸ Nat.gcd_dvd_right 3 d
        have hge3 : 3 ≤ d := Nat.le_of_dvd (by omega) hd3
        rw [h3]; omega⟩
  · intro g hg
    have hdiff : (g : ℤ) * ((g : ℤ) + 1) - 2 * (3 * (g : ℤ) - 3) =
        ((g : ℤ) - 2) * ((g : ℤ) - 3) := by ring
    have hle : 2 * (3 * g - 3) ≤ g * (g + 1) := by
      have h0 : 0 ≤ ((g : ℤ) - 2) * ((g : ℤ) - 3) := by
        by_cases h2 : g = 2
        · subst h2; norm_num
        · have : 3 ≤ g := by omega
          nlinarith
      zify [show 3 ≤ 3 * g by omega]
      linarith
    refine ⟨hle, ?_, ?_⟩
    · constructor
      · intro heq
        have hz : 2 * (3 * (g : ℤ) - 3) = (g : ℤ) * ((g : ℤ) + 1) := by
          zify [show 3 ≤ 3 * g by omega] at heq; exact heq
        have h0 : ((g : ℤ) - 2) * ((g : ℤ) - 3) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h | h <;> omega
      · rintro (rfl | rfl) <;> norm_num
    · intro h4
      refine ⟨by zify [show 3 ≤ 3 * g by omega]; nlinarith, ?_⟩
      zify [show 3 ≤ 3 * g by omega, show 2 ≤ g by omega, show 3 ≤ g by omega, hle]
      ring
