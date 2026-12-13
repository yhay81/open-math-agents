import OMAStatements.S_mo_332041

open scoped RealInnerProductSpace

private lemma rpow_sub_two_mul_sq {a p : ℝ} (ha : 0 ≤ a) (hp : 2 ≤ p) :
    a ^ (p - 2) * a ^ 2 = a ^ p := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  · rw [← Real.rpow_natCast a 2, ← Real.rpow_add hpos]
    congr 1; push_cast; ring

private lemma rpow_sub_two_mul_self {a p : ℝ} (ha : 0 ≤ a) (hp : 2 ≤ p) :
    a ^ (p - 2) * a = a ^ (p - 1) := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hp1 : p - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hp1]
  · rw [← Real.rpow_add_one hpos.ne']
    congr 1; ring

private lemma rpow_sub_one_mul_self {a p : ℝ} (ha : 0 ≤ a) (hp : 2 ≤ p) :
    a ^ (p - 1) * a = a ^ p := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  · rw [← Real.rpow_add_one hpos.ne']
    congr 1; ring

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  set a := ‖u‖
  set b := ‖v‖
  have ha : 0 ≤ a := norm_nonneg u
  have hb : 0 ≤ b := norm_nonneg v
  have hcs : ⟪u, v⟫ ≤ a * b := real_inner_le_norm u v
  have hexpand : ⟪a ^ (p - 2) • u - b ^ (p - 2) • v, u - v⟫ =
      (a ^ (p - 1) - b ^ (p - 1)) * (a - b) +
        (a ^ (p - 2) + b ^ (p - 2)) * (a * b - ⟪u, v⟫) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    simp only [RCLike.conj_to_real]
    have ha2 : a ^ (p - 2) * a ^ 2 = a ^ p := rpow_sub_two_mul_sq ha hp
    have hb2 : b ^ (p - 2) * b ^ 2 = b ^ p := rpow_sub_two_mul_sq hb hp
    have ha1 : a ^ (p - 2) * a = a ^ (p - 1) := rpow_sub_two_mul_self ha hp
    have hb1 : b ^ (p - 2) * b = b ^ (p - 1) := rpow_sub_two_mul_self hb hp
    have ha3 : a ^ (p - 1) * a = a ^ p := rpow_sub_one_mul_self ha hp
    have hb3 : b ^ (p - 1) * b = b ^ p := rpow_sub_one_mul_self hb hp
    change a ^ (p - 2) * a ^ 2 - a ^ (p - 2) * ⟪v, u⟫ - (b ^ (p - 2) * ⟪v, u⟫ - b ^ (p - 2) * b ^ 2) =
      (a ^ (p - 1) - b ^ (p - 1)) * (a - b) + (a ^ (p - 2) + b ^ (p - 2)) * (a * b - ⟪v, u⟫)
    linear_combination ha2 + hb2 - ha3 - hb3 - b * ha1 - a * hb1
  have hterm1 : 0 ≤ (a ^ (p - 1) - b ^ (p - 1)) * (a - b) := by
    have hp1 : 0 ≤ p - 1 := by linarith
    rcases le_total a b with hab | hba
    · have hr : a ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow ha hab hp1
      nlinarith
    · have hr : b ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hb hba hp1
      nlinarith
  have hpow_nonneg : 0 ≤ a ^ (p - 2) + b ^ (p - 2) :=
    add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  have hterm2 : 0 ≤ (a ^ (p - 2) + b ^ (p - 2)) * (a * b - ⟪u, v⟫) :=
    mul_nonneg hpow_nonneg (sub_nonneg.mpr hcs)
  refine ⟨by rw [hexpand]; linarith, ?_⟩
  constructor
  · intro hzero
    rw [hexpand] at hzero
    have ht1 : (a ^ (p - 1) - b ^ (p - 1)) * (a - b) = 0 := by linarith
    have ht2 : (a ^ (p - 2) + b ^ (p - 2)) * (a * b - ⟪u, v⟫) = 0 := by linarith
    have hab : a = b := by
      have hp1 : 0 < p - 1 := by linarith
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have hr : a ^ (p - 1) < b ^ (p - 1) := Real.rpow_lt_rpow ha hlt hp1
        nlinarith
      · exact heq
      · have hr : b ^ (p - 1) < a ^ (p - 1) := Real.rpow_lt_rpow hb hgt hp1
        nlinarith
    rcases ha.eq_or_lt with ha0 | hapos
    · have hu0 : u = 0 := norm_eq_zero.mp ha0.symm
      have hv0 : v = 0 := norm_eq_zero.mp (hab.symm.trans ha0.symm)
      rw [hu0, hv0]
    · have hsum_pos : 0 < a ^ (p - 2) + b ^ (p - 2) :=
        add_pos (Real.rpow_pos_of_pos hapos _) (Real.rpow_pos_of_pos (hab ▸ hapos) _)
      have hinner : ⟪u, v⟫ = a * b := by
        have := (mul_eq_zero.mp ht2).resolve_left hsum_pos.ne'
        linarith
      have hdiff : ‖u - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real]
        change a ^ 2 - 2 * ⟪u, v⟫ + b ^ 2 = 0
        rw [hinner, hab]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro rfl
    simp
