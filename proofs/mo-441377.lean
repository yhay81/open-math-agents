import OMAStatements.S_mo_441377
import Mathlib

open OMA.S_mo_441377

private lemma coeff_eq_zero_of_lt_orderTop {K : Type*} [CommRing K] {f : LaurentSeries K}
    {m n : ℤ} (ho : f.orderTop ≥ (m : WithTop ℤ)) (hlt : n < m) : f.coeff n = 0 := by
  by_contra hne
  have hle : f.orderTop ≤ (n : WithTop ℤ) := HahnSeries.orderTop_le_of_coeff_ne_zero hne
  have : (m : WithTop ℤ) ≤ (n : WithTop ℤ) := le_trans ho hle
  have : m ≤ n := WithTop.coe_le_coe.mp this
  omega

private lemma coeff_mul_of_lower {K : Type*} [CommRing K] {f g : LaurentSeries K}
    {m n : ℤ} (hf : f.orderTop ≥ (m : WithTop ℤ)) (hg : g.orderTop ≥ (n : WithTop ℤ)) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = m + n := (Finset.mem_antidiagonal.mp hab).2.2
    by_cases ha : a < m
    · rw [coeff_eq_zero_of_lt_orderTop hf ha, zero_mul]
    · have hb : b < n := by
        by_contra hb'; push Not at hb'
        have ha' : a = m := by omega
        have hb'' : b = n := by omega
        exact hne (Prod.ext ha' hb'')
      rw [coeff_eq_zero_of_lt_orderTop hg hb, mul_zero]
  · intro h
    rw [Finset.mem_antidiagonal] at h
    by_cases hfm : f.coeff m = 0
    · simp [hfm]
    · by_cases hgn : g.coeff n = 0
      · simp [hgn]
      · exact absurd ⟨hfm, hgn, rfl⟩ h

private lemma orderTop_mul_ge {K : Type*} [CommRing K] {f g : LaurentSeries K}
    {m n : ℤ} (hf : f.orderTop ≥ (m : WithTop ℤ)) (hg : g.orderTop ≥ (n : WithTop ℤ)) :
    (f * g).orderTop ≥ ((m + n : ℤ) : WithTop ℤ) := by
  by_cases h0 : f * g = 0
  · simp [h0]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (f * g).orderTop = (k : WithTop ℤ) :=
      WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h0) |>.imp fun k hk => hk.symm
    rw [hk]
    exact_mod_cast (show m + n ≤ k by
      by_contra hlt; push Not at hlt
      have hne : (f * g).coeff k ≠ 0 := HahnSeries.coeff_orderTop_ne hk
      rw [HahnSeries.coeff_mul] at hne
      apply hne
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      have hsum : a + b = k := (Finset.mem_antidiagonal.mp hab).2.2
      by_cases ha : a < m
      · rw [coeff_eq_zero_of_lt_orderTop hf ha, zero_mul]
      · have hb : b < n := by omega
        rw [coeff_eq_zero_of_lt_orderTop hg hb, mul_zero])

theorem OMA.solution : type_of% @OMA.S_mo_441377.main := by
  intro K _
  constructor
  · intro f
    simp [res, laurentDeriv]
  · intro x y ω hx hx2 hx1 hy hy3 hy2 hω hω0 hω1
    have hω_res : res K ω = 0 := coeff_eq_zero_of_lt_orderTop hω (by omega)
    have hxω_ord : (x * ω).orderTop ≥ ((-2 : ℤ) : WithTop ℤ) := by
      simpa using orderTop_mul_ge hx hω
    have hxω_res : res K (x * ω) = 0 := by
      change (x * ω).coeff (-1) = 0
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      have hsum : a + b = -1 := (Finset.mem_antidiagonal.mp hab).2.2
      by_cases ha : a < -2
      · rw [coeff_eq_zero_of_lt_orderTop hx ha, zero_mul]
      · by_cases hb : b < 0
        · rw [coeff_eq_zero_of_lt_orderTop hω hb, mul_zero]
        · have : (a = -2 ∧ b = 1) ∨ (a = -1 ∧ b = 0) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hω1]
          · simp [hx1]
    have hx_ne : x ≠ 0 := fun h => by simp [h] at hx2
    have hx_ot : x.orderTop = ((-2 : ℤ) : WithTop ℤ) := by
      apply le_antisymm
      · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hx2]; exact one_ne_zero)
      · exact hx
    have hinv_ot : x⁻¹.orderTop = ((2 : ℤ) : WithTop ℤ) := by
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_ne
      have hne : x⁻¹ ≠ 0 := inv_ne_zero hx_ne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hne)
      have hm' : x⁻¹.orderTop = (m : WithTop ℤ) := hm.symm
      have hle : ((-2 + m : ℤ) : WithTop ℤ) ≤ (x * x⁻¹).orderTop :=
        orderTop_mul_ge hx hm'.ge
      have h1 : (1 : LaurentSeries K).orderTop = ((0 : ℤ) : WithTop ℤ) := by simp
      rw [hmul, h1] at hle
      have hcm : (x * x⁻¹).coeff (-2 + m) = x.coeff (-2) * x⁻¹.coeff m :=
        coeff_mul_of_lower hx hm'.ge
      have hm_ne : x⁻¹.coeff m ≠ 0 := HahnSeries.coeff_orderTop_ne hm'
      rw [hmul, hx2, one_mul] at hcm
      have hm2 : -2 + m = 0 := by
        by_contra hne0
        have : (1 : LaurentSeries K).coeff (-2 + m) = 0 := by
          simp [HahnSeries.coeff_one, hne0]
        rw [this] at hcm
        exact hm_ne hcm.symm
      rw [hm']; exact_mod_cast (by omega : m = 2)
    have hinv2 : x⁻¹.coeff 2 = 1 := by
      have hcm : (x * x⁻¹).coeff (-2 + 2) = x.coeff (-2) * x⁻¹.coeff 2 :=
        coeff_mul_of_lower hx hinv_ot.ge
      rw [mul_inv_cancel₀ hx_ne, hx2, one_mul] at hcm
      simpa using hcm.symm
    have hres_mid : res K (y * x⁻¹ * ω) = -1 := by
      change (y * x⁻¹ * ω).coeff (-1) = -1
      have hyx_ot : (y * x⁻¹).orderTop ≥ ((-1 : ℤ) : WithTop ℤ) := by
        simpa using orderTop_mul_ge hy hinv_ot.ge
      have hyx_m1 : (y * x⁻¹).coeff (-1) = -1 := by
        have := coeff_mul_of_lower hy hinv_ot.ge
        rw [show (-3 : ℤ) + 2 = -1 by omega, hy3, hinv2, mul_one] at this
        exact this
      have := coeff_mul_of_lower hyx_ot hω
      rw [show (-1 : ℤ) + 0 = -1 by omega, hyx_m1, hω0, mul_one] at this
      exact this
    exact ⟨hω_res, hres_mid, hxω_res⟩
