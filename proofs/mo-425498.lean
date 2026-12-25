import OMAStatements.S_mo_425498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    set s : ℝ := a * x + b * y
    have hD1 : (min 0 (a + b) ≤ s ∧ s ≤ max 0 (a + b)) ∨
               (min a b ≤ s ∧ s ≤ max a b) := by
      by_cases hab : 0 ≤ a + b
      · by_cases ha : 0 ≤ a
        · by_cases hb : 0 ≤ b
          · left; exact ⟨by rw [min_eq_left hab]; nlinarith, by rw [max_eq_right hab]; nlinarith⟩
          · -- a >= 0, b < 0, a+b >= 0 => min(0, a+b) = 0, max = a+b; min(a,b) = b, max = a
            right; exact ⟨by rw [min_eq_right (by linarith)]; nlinarith,
                          by rw [max_eq_left (by linarith)]; nlinarith⟩
        · -- a < 0, a+b >= 0 => b > 0 => min(a,b) = a, max = b
          right; exact ⟨by rw [min_eq_left (by linarith)]; nlinarith,
                        by rw [max_eq_right (by linarith)]; nlinarith⟩
      · by_cases ha : 0 ≤ a
        · -- a >= 0, a+b < 0 => b < 0 => min(a,b) = b, max = a
          right; exact ⟨by rw [min_eq_right (by linarith)]; nlinarith,
                        by rw [max_eq_left (by linarith)]; nlinarith⟩
        · by_cases hb : 0 ≤ b
          · right; exact ⟨by rw [min_eq_left (by linarith)]; nlinarith,
                          by rw [max_eq_right (by linarith)]; nlinarith⟩
          · left; exact ⟨by rw [min_eq_right (by linarith)]; nlinarith,
                         by rw [max_eq_left (by linarith)]; nlinarith⟩
    rcases hD1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · by_cases hd : a + b = 0
      · refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, Or.inl rfl, ?_⟩
        rw [hd, min_self] at hlo; rw [hd, max_self] at hhi; linarith
      · by_cases hpos : 0 < a + b
        · rw [min_eq_left (le_of_lt hpos)] at hlo
          rw [max_eq_right (le_of_lt hpos)] at hhi
          refine ⟨s / (a + b), s / (a + b), div_nonneg hlo (le_of_lt hpos),
            (div_le_one hpos).mpr hhi, div_nonneg hlo (le_of_lt hpos),
            (div_le_one hpos).mpr hhi, Or.inl rfl, ?_⟩
          field_simp [hd]
        · have hneg : a + b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
          rw [min_eq_right (le_of_lt hneg)] at hlo
          rw [max_eq_left (le_of_lt hneg)] at hhi
          refine ⟨s / (a + b), s / (a + b),
            div_nonneg_of_nonpos hhi (le_of_lt hneg),
            by rw [div_le_one_of_neg hneg]; exact hlo,
            div_nonneg_of_nonpos hhi (le_of_lt hneg),
            by rw [div_le_one_of_neg hneg]; exact hlo,
            Or.inl rfl, ?_⟩
          field_simp [hd]
    · by_cases hd : a - b = 0
      · refine ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, Or.inr (by norm_num), ?_⟩
        have hab' : a = b := sub_eq_zero.mp hd
        rw [hab', min_self] at hlo; rw [hab', max_self] at hhi; linarith
      · by_cases hpos : 0 < a - b
        · have hle : b ≤ a := by linarith
          rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
          let u : ℝ := (s - b) / (a - b)
          refine ⟨u, 1 - u, div_nonneg (by linarith) (le_of_lt hpos),
            (div_le_one hpos).mpr (by linarith),
            by linarith [(div_le_one hpos).mpr (show s - b ≤ a - b by linarith)],
            by linarith [div_nonneg (show 0 ≤ s - b by linarith) (le_of_lt hpos)],
            Or.inr (by ring), ?_⟩
          dsimp [u]; field_simp [hd]; ring
        · have hneg : a - b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
          have hle : a ≤ b := by linarith
          rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
          let u : ℝ := (s - b) / (a - b)
          refine ⟨u, 1 - u, div_nonneg_of_nonpos (by linarith) (le_of_lt hneg),
            by rw [show u = (s - b) / (a - b) from rfl, div_le_one_of_neg hneg]; linarith,
            by
              have : u ≤ 1 := by
                rw [show u = (s - b) / (a - b) from rfl, div_le_one_of_neg hneg]; linarith
              linarith,
            by
              have : 0 ≤ u := div_nonneg_of_nonpos (by linarith) (le_of_lt hneg)
              linarith,
            Or.inr (by ring), ?_⟩
          dsimp [u]; field_simp [hd]; ring
  · have hsqrt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
