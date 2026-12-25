import OMAStatements.S_arxiv_2310_17564
import Mathlib

open OMA.S_arxiv_2310_17564

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17564.main := by
  have hnum_of_coprime : ∀ (a b : ℤ), 0 < b → IsCoprime a b → ((a : ℚ) / (b : ℚ)).num = a := by
    intro a b hb hcop
    set q : ℚ := (a : ℚ) / (b : ℚ)
    have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
    have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
      field_simp [hbq, hdq] at h1
      linarith
    have hcross : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_q
    have hcop_q : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
    have hdvd1 : b ∣ (q.den : ℤ) := hcop.symm.dvd_of_dvd_mul_left ⟨q.num, by linarith⟩
    have hdvd2 : (q.den : ℤ) ∣ b := hcop_q.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
    have hb_eq : b = (q.den : ℤ) :=
      Int.dvd_antisymm (le_of_lt hb) (Int.natCast_nonneg q.den) hdvd1 hdvd2
    rw [hb_eq] at hcross
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr q.pos.ne') hcross
  have heven_add_two : ∀ (q : ℚ) (n : ℤ), q ∈ evenRat → q + 2 * (n : ℚ) ∈ evenRat := by
    intro q n hq
    show Even (q + 2 * (n : ℚ)).num
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hnum_q : (q.num : ℚ) = q * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      field_simp [hd] at h1
      linarith
    have hq_eq : q + 2 * (n : ℚ) = ((q.num + 2 * n * (q.den : ℤ) : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) := by
      push_cast
      field_simp [hd]
      linarith
    have hcop : IsCoprime (q.num + 2 * n * (q.den : ℤ)) (q.den : ℤ) := by
      have h1 : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
      obtain ⟨a, b, hab⟩ := h1
      exact ⟨a, b - 2 * n * a, by linear_combination hab⟩
    rw [hq_eq, hnum_of_coprime _ _ (Int.natCast_pos.mpr q.pos) hcop]
    obtain ⟨k, hk⟩ := hq
    exact ⟨k + n * (q.den : ℤ), by linarith⟩
  have heven_neg : ∀ q : ℚ, q ∈ evenRat → -q ∈ evenRat := by
    intro q hq
    show Even (-q).num
    rw [Rat.neg_num]
    exact hq.neg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Generators preserve evenRat
    intro q hq
    refine ⟨heven_neg q hq, heven_neg q hq, ?_⟩
    unfold symTau
    have := heven_add_two q (-1) hq
    simpa [sub_eq_add_neg] using this
  · -- (2) Commuting involutions and D_infinity relation
    intro q
    exact ⟨neg_neg q, neg_neg q, rfl, by unfold symAlpha symTau; ring⟩
  · -- (3) Equivalence relation
    refine ⟨?_, ?_, ?_⟩
    · intro q; exact ⟨0, Or.inl (by simp)⟩
    · rintro q₁ q₂ ⟨n, h | h⟩
      · exact ⟨-n, Or.inl (by push_cast; linarith)⟩
      · exact ⟨n, Or.inr (by rw [h]; push_cast; ring)⟩
    · rintro q₁ q₂ q₃ ⟨n₁, h₁ | h₁⟩ ⟨n₂, h₂ | h₂⟩
      · exact ⟨n₁ + n₂, Or.inl (by push_cast; linarith)⟩
      · exact ⟨n₁ + n₂, Or.inr (by rw [h₂, h₁]; push_cast; ring)⟩
      · exact ⟨n₁ - n₂, Or.inr (by rw [h₂, h₁]; push_cast; ring)⟩
      · exact ⟨n₁ - n₂, Or.inl (by rw [h₂, h₁]; push_cast; ring)⟩
  · -- (4) Matches paper's fraction formula c'/d' = ±(c + 2nd)/d
    intro c d c' d' hd _
    have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hfrac : ∀ n : ℤ, ((c : ℚ) + 2 * (n : ℚ) * d) / d = (c : ℚ) / d + 2 * (n : ℚ) := by
      intro n; field_simp [hdq]
    unfold diskEquiv
    simp_rw [hfrac]
  · -- (5) diskEquiv preserves evenRat
    rintro q₁ q₂ ⟨n, h | h⟩
    · constructor
      · intro h1; rw [h]; exact heven_add_two q₁ n h1
      · intro h2
        have hq1 : q₁ = q₂ + 2 * ((-n : ℤ) : ℚ) := by push_cast; linarith
        rw [hq1]; exact heven_add_two q₂ (-n) h2
    · constructor
      · intro h1; rw [h]; exact heven_neg _ (heven_add_two q₁ n h1)
      · intro h2
        have hq1 : q₁ = -q₂ + 2 * ((-n : ℤ) : ℚ) := by push_cast; linarith
        rw [hq1]; exact heven_add_two (-q₂) (-n) (heven_neg q₂ h2)
  · -- (6) Generators lie in diskEquiv
    intro q
    exact ⟨⟨0, Or.inr (by simp [symAlpha])⟩, ⟨-1, Or.inl (by unfold symTau; norm_num; ring)⟩⟩
  · -- (7) Example ex:bands: 2/1 ~ 0
    exact ⟨-1, Or.inl (by norm_num)⟩
  · -- (8) 4/5 ≁ 2/3
    rintro ⟨n, h | h⟩
    · have h15 : (15 : ℤ) * (2 * n) = -2 := by
        have : ((15 * (2 * n) : ℤ) : ℚ) = ((-2 : ℤ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    · have h15 : (15 : ℤ) * (2 * n) = -22 := by
        have : ((15 * (2 * n) : ℤ) : ℚ) = ((-22 : ℤ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
  · -- (9) q_m = 2 / (2m + 1) lies in evenRat
    intro m
    show Even ((2 : ℚ) / (2 * (m : ℚ) + 1)).num
    have hcop : IsCoprime (2 : ℤ) (2 * (m : ℤ) + 1) := ⟨-(m : ℤ), 1, by ring⟩
    have hpos : (0 : ℤ) < 2 * (m : ℤ) + 1 := by omega
    have heq : (2 : ℚ) / (2 * (m : ℚ) + 1) = ((2 : ℤ) : ℚ) / ((2 * (m : ℤ) + 1 : ℤ) : ℚ) := by
      push_cast; rfl
    rw [heq, hnum_of_coprime 2 (2 * (m : ℤ) + 1) hpos hcop]
    exact even_two
  · -- (10) Infinite ribbon family q_m = 2 / (2m + 1) is pairwise non-equivalent
    intro m₁ m₂ hne ⟨n, h⟩
    have hpos1 : (0 : ℚ) < 2 * (m₁ : ℚ) + 1 := by positivity
    have hpos2 : (0 : ℚ) < 2 * (m₂ : ℚ) + 1 := by positivity
    have hq1_le : (2 : ℚ) / (2 * (m₁ : ℚ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hpos1]; linarith [Nat.cast_nonneg (α := ℚ) m₁]
    have hq2_le : (2 : ℚ) / (2 * (m₂ : ℚ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hpos2]; linarith [Nat.cast_nonneg (α := ℚ) m₂]
    have hq1_pos : (0 : ℚ) < 2 / (2 * (m₁ : ℚ) + 1) := div_pos (by norm_num) hpos1
    have hq2_pos : (0 : ℚ) < 2 / (2 * (m₂ : ℚ) + 1) := div_pos (by norm_num) hpos2
    rcases h with h | h
    · have hn_lt : (n : ℚ) < 1 := by linarith
      have hn_gt : (-1 : ℚ) < (n : ℚ) := by linarith
      have hn0 : n = 0 := by
        have h1 : n < 1 := by exact_mod_cast hn_lt
        have h2 : -1 < n := by exact_mod_cast hn_gt
        omega
      rw [hn0] at h
      simp only [Int.cast_zero, mul_zero, add_zero] at h
      have hden : 2 * (m₁ : ℚ) + 1 = 2 * (m₂ : ℚ) + 1 := by
        field_simp [hpos1.ne', hpos2.ne'] at h; linarith
      have hm : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
      exact hne (by exact_mod_cast hm)
    · have hsum_gt : (0 : ℚ) < 2 / (2 * (m₁ : ℚ) + 1) + 2 / (2 * (m₂ : ℚ) + 1) :=
        add_pos hq1_pos hq2_pos
      have hsum_lt : 2 / (2 * (m₁ : ℚ) + 1) + 2 / (2 * (m₂ : ℚ) + 1) < 4 := by
        rcases Nat.eq_zero_or_pos m₁ with rfl | hm1
        · have hm2 : 0 < m₂ := Nat.pos_of_ne_zero (Ne.symm hne)
          have hm2q : (1 : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hm2
          have hq2_lt : (2 : ℚ) / (2 * (m₂ : ℚ) + 1) < 2 := by
            rw [div_lt_iff₀ hpos2]; linarith
          norm_num at hq2_lt ⊢; linarith
        · have hm1q : (1 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm1
          have hq1_lt : (2 : ℚ) / (2 * (m₁ : ℚ) + 1) < 2 := by
            rw [div_lt_iff₀ hpos1]; linarith
          linarith
      have hneg2n : -(2 * (n : ℚ)) = 2 / (2 * (m₁ : ℚ) + 1) + 2 / (2 * (m₂ : ℚ) + 1) := by linarith
      have hn_eq : n = -1 := by
        have h1 : n < 0 := by
          have : (n : ℚ) < 0 := by linarith
          exact_mod_cast this
        have h2 : -2 < n := by
          have : (-2 : ℚ) < (n : ℚ) := by linarith
          exact_mod_cast this
        omega
      rw [hn_eq] at hneg2n
      push_cast at hneg2n
      have hsum2 : (2 : ℚ) / (2 * (m₁ : ℚ) + 1) + 2 / (2 * (m₂ : ℚ) + 1) = 2 := by linarith
      rcases Nat.eq_zero_or_pos m₁ with rfl | hm1
      · norm_num at hsum2; linarith
      · rcases Nat.eq_zero_or_pos m₂ with rfl | hm2
        · norm_num at hsum2; linarith
        · have hm1q : (1 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm1
          have hm2q : (1 : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hm2
          have h1_le : (2 : ℚ) / (2 * (m₁ : ℚ) + 1) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ hpos1 (by norm_num)]; linarith
          have h2_le : (2 : ℚ) / (2 * (m₂ : ℚ) + 1) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ hpos2 (by norm_num)]; linarith
          linarith
