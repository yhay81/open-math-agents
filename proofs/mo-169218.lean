import OMAStatements.S_mo_169218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  have hS3 : OMA.S_mo_169218.S3 = ({(3, 3, 3), (2, 3, 6), (2, 4, 4)} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [OMA.S_mo_169218.S3, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hab, hbc, hsum⟩
      have ha_pos : (0 : ℚ) < a := Nat.cast_pos.mpr ha
      have hb_pos : (0 : ℚ) < b := Nat.cast_pos.mpr (by omega)
      have hc_pos : (0 : ℚ) < c := Nat.cast_pos.mpr (by omega)
      have hab_q : (a : ℚ) ≤ b := Nat.cast_le.mpr hab
      have hbc_q : (b : ℚ) ≤ c := Nat.cast_le.mpr hbc
      have ha_le : a ≤ 3 := by
        by_contra hgt
        have ha4 : (4 : ℚ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
        have hle : (1 : ℚ) / a + 1 / b + 1 / c ≤ 3 / 4 := by
          have h1 : (1 : ℚ) / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ha4
          have h2 : (1 : ℚ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (le_trans ha4 hab_q)
          have h3 : (1 : ℚ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (le_trans ha4 (le_trans hab_q hbc_q))
          linarith
        rw [hsum] at hle; norm_num at hle
      have ha_ge : 2 ≤ a := by
        by_contra hlt
        have ha1 : a = 1 := by omega
        subst ha1; norm_num at hsum
        have hpos : (0 : ℚ) < (1 : ℚ) / b + (1 : ℚ) / c := by positivity
        have hz : (1 : ℚ) / b + (1 : ℚ) / c = 0 := by
          simp only [inv_eq_one_div] at hsum; linarith
        linarith
      interval_cases a
      · have hb_ge : 3 ≤ b := by
          by_contra hlt
          have hb2 : b = 2 := by omega
          subst hb2; norm_num at hsum; omega
        have hb_le : b ≤ 4 := by
          by_contra hgt
          have hb5 : (5 : ℚ) ≤ b := by exact_mod_cast (show 5 ≤ b by omega)
          have h1 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hb5
          have h2 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (le_trans hb5 hbc_q)
          have hle : (1 : ℚ) / 2 + 1 / b + 1 / c ≤ 9 / 10 := by linarith
          norm_num at hsum; simp only [one_div] at hle; linarith
        interval_cases b
        · have hc : (c : ℚ) = 6 := by
            norm_num at hsum; field_simp [ne_of_gt hc_pos] at hsum; linarith
          exact Or.inr (Or.inl ⟨rfl, rfl, by exact_mod_cast hc⟩)
        · have hc : (c : ℚ) = 4 := by
            norm_num at hsum; field_simp [ne_of_gt hc_pos] at hsum; linarith
          exact Or.inr (Or.inr ⟨rfl, rfl, by exact_mod_cast hc⟩)
      · have hb_le : b ≤ 3 := by
          by_contra hgt
          have hb4 : (4 : ℚ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
          have h1 : (1 : ℚ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hb4
          have h2 : (1 : ℚ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (le_trans hb4 hbc_q)
          have hle : (1 : ℚ) / 3 + 1 / b + 1 / c ≤ 5 / 6 := by linarith
          norm_num at hsum; simp only [one_div] at hle; linarith
        have hb3 : b = 3 := by omega
        subst hb3
        have hc : (c : ℚ) = 3 := by
          norm_num at hsum; field_simp [ne_of_gt hc_pos] at hsum; linarith
        exact Or.inl ⟨rfl, rfl, by exact_mod_cast hc⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  have hS4 : OMA.S_mo_169218.S4 =
      ({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
        (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8),
        (2, 5, 5, 10), (2, 6, 6, 6),
        (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6),
        (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c, d⟩
    simp only [OMA.S_mo_169218.S4, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hab, hbc, hcd, hsum⟩
      have hb_pos : (0 : ℚ) < b := Nat.cast_pos.mpr (by omega)
      have hc_pos : (0 : ℚ) < c := Nat.cast_pos.mpr (by omega)
      have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr (by omega)
      have hab_q : (a : ℚ) ≤ b := Nat.cast_le.mpr hab
      have hbc_q : (b : ℚ) ≤ c := Nat.cast_le.mpr hbc
      have hcd_q : (c : ℚ) ≤ d := Nat.cast_le.mpr hcd
      have ha_ge : 2 ≤ a := by
        by_contra hlt; have : a = 1 := by omega
        subst this; norm_num at hsum
        have : (0 : ℚ) < 1 / b + 1 / c + 1 / d := by positivity
        try simp only [inv_eq_one_div] at hsum; linarith
      have ha_le : a ≤ 4 := by
        by_contra hgt; have ha5 : (5 : ℚ) ≤ a := by exact_mod_cast (show 5 ≤ a by omega)
        have h1 : (1 : ℚ) / a ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) ha5
        have h2 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h4 : (1 : ℚ) / d ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hle : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d ≤ 4 / 5 := by linarith
        rw [hsum] at hle; norm_num at hle
      interval_cases a
      · have hb_ge : 3 ≤ b := by
          by_contra hlt; have : b = 2 := by omega
          subst this; norm_num at hsum
          have : (0 : ℚ) < 1 / c + 1 / d := by positivity
          try simp only [inv_eq_one_div] at hsum; linarith
        have hb_le : b ≤ 6 := by
          by_contra hgt; have hb7 : (7 : ℚ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
          have h1 : (1 : ℚ) / b ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hb7
          have h2 : (1 : ℚ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          have h3 : (1 : ℚ) / d ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
        interval_cases b
        · have hc_ge : 7 ≤ c := by
            by_contra hlt
            have hc6 : (c : ℚ) ≤ 6 := by exact_mod_cast (show c ≤ 6 by omega)
            have : (1 : ℚ) / 6 ≤ 1 / c := one_div_le_one_div_of_le hc_pos hc6
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; have : (0 : ℚ) < 1 / d := by positivity
            linarith
          have hc_le : c ≤ 12 := by
            by_contra hgt; have hc13 : (13 : ℚ) ≤ c := by exact_mod_cast (show 13 ≤ c by omega)
            have h1 : (1 : ℚ) / c ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) hc13
            have h2 : (1 : ℚ) / d ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
          interval_cases c
          · have hd : (d : ℚ) = 42 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 42 by exact_mod_cast hd]
          · have hd : (d : ℚ) = 24 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 24 by exact_mod_cast hd]
          · have hd : (d : ℚ) = 18 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 18 by exact_mod_cast hd]
          · have hd : (d : ℚ) = 15 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 15 by exact_mod_cast hd]
          · norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum
            have : 5 * d = 66 := by exact_mod_cast (show (5 : ℚ) * d = 66 by linarith)
            omega
          · have hd : (d : ℚ) = 12 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 12 by exact_mod_cast hd]
        · have hc_ge : 5 ≤ c := by
            by_contra hlt
            have hc4 : (c : ℚ) ≤ 4 := by exact_mod_cast (show c ≤ 4 by omega)
            have : (1 : ℚ) / 4 ≤ 1 / c := one_div_le_one_div_of_le hc_pos hc4
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; have : (0 : ℚ) < 1 / d := by positivity
            linarith
          have hc_le : c ≤ 8 := by
            by_contra hgt; have hc9 : (9 : ℚ) ≤ c := by exact_mod_cast (show 9 ≤ c by omega)
            have h1 : (1 : ℚ) / c ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hc9
            have h2 : (1 : ℚ) / d ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
          interval_cases c
          · have hd : (d : ℚ) = 20 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 20 by exact_mod_cast hd]
          · have hd : (d : ℚ) = 12 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 12 by exact_mod_cast hd]
          · norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum
            have : 3 * d = 28 := by exact_mod_cast (show (3 : ℚ) * d = 28 by linarith)
            omega
          · have hd : (d : ℚ) = 8 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 8 by exact_mod_cast hd]
        · have hc_le : c ≤ 6 := by
            by_contra hgt; have hc7 : (7 : ℚ) ≤ c := by exact_mod_cast (show 7 ≤ c by omega)
            have h1 : (1 : ℚ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hc7
            have h2 : (1 : ℚ) / d ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
          interval_cases c
          · have hd : (d : ℚ) = 10 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 10 by exact_mod_cast hd]
          · norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum
            have : 4 * d = 30 := by exact_mod_cast (show (4 : ℚ) * d = 30 by linarith)
            omega
        · have hc_le : c ≤ 6 := by
            by_contra hgt; have hc7 : (7 : ℚ) ≤ c := by exact_mod_cast (show 7 ≤ c by omega)
            have h1 : (1 : ℚ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hc7
            have h2 : (1 : ℚ) / d ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
          have hc6 : c = 6 := by omega
          subst hc6
          have hd : (d : ℚ) = 6 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
          simp [show d = 6 by exact_mod_cast hd]
      · have hb_le : b ≤ 4 := by
          by_contra hgt; have hb5 : (5 : ℚ) ≤ b := by exact_mod_cast (show 5 ≤ b by omega)
          have h1 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hb5
          have h2 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          have h3 : (1 : ℚ) / d ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
        interval_cases b
        · have hc_ge : 4 ≤ c := by
            by_contra hlt; have : c = 3 := by omega
            subst this; norm_num at hsum; try simp only [inv_eq_one_div] at hsum
            have : (0 : ℚ) < 1 / d := by positivity
            linarith
          have hc_le : c ≤ 6 := by
            by_contra hgt; have hc7 : (7 : ℚ) ≤ c := by exact_mod_cast (show 7 ≤ c by omega)
            have h1 : (1 : ℚ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hc7
            have h2 : (1 : ℚ) / d ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
          interval_cases c
          · have hd : (d : ℚ) = 12 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 12 by exact_mod_cast hd]
          · norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum
            have : 2 * d = 15 := by exact_mod_cast (show (2 : ℚ) * d = 15 by linarith)
            omega
          · have hd : (d : ℚ) = 6 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
            simp [show d = 6 by exact_mod_cast hd]
        · have hc_le : c ≤ 4 := by
            by_contra hgt; have hc5 : (5 : ℚ) ≤ c := by exact_mod_cast (show 5 ≤ c by omega)
            have h1 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hc5
            have h2 : (1 : ℚ) / d ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
          have hc4 : c = 4 := by omega
          subst hc4
          have hd : (d : ℚ) = 6 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
          simp [show d = 6 by exact_mod_cast hd]
      · have hb_le : b ≤ 4 := by
          by_contra hgt; have hb5 : (5 : ℚ) ≤ b := by exact_mod_cast (show 5 ≤ b by omega)
          have h1 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hb5
          have h2 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          have h3 : (1 : ℚ) / d ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
        have hb4 : b = 4 := by omega
        subst hb4
        have hc_le : c ≤ 4 := by
          by_contra hgt; have hc5 : (5 : ℚ) ≤ c := by exact_mod_cast (show 5 ≤ c by omega)
          have h1 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hc5
          have h2 : (1 : ℚ) / d ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          norm_num at hsum; try simp only [inv_eq_one_div] at hsum; linarith
        have hc4 : c = 4 := by omega
        subst hc4
        have hd : (d : ℚ) = 4 := by norm_num at hsum; field_simp [ne_of_gt hd_pos] at hsum; linarith
        simp [show d = 4 by exact_mod_cast hd]
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num
  constructor
  · rw [hS3, Set.ncard_coe_finset]; decide
  · rw [hS4, Set.ncard_coe_finset]; decide
