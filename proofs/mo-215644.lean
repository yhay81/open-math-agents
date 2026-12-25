import OMAStatements.S_mo_215644
import Mathlib

section Helpers

open OMA.S_mo_215644

private lemma c2_parity (v : K0P2) : 2 ∣ c1 v ^ 2 - twoCh2 v := by
  rcases v with ⟨a, b, c⟩
  unfold c1 twoCh2
  dsimp only
  have heq : (b + 2 * c) ^ 2 - (b + 4 * c) = b * (b - 1) + 4 * c * (b + c - 1) := by ring
  rw [heq]
  have h1 : 2 ∣ b * (b - 1) := by
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  exact dvd_add h1 ⟨2 * c * (b + c - 1), by ring⟩

private lemma two_mul_c2 (v : K0P2) : 2 * c2 v = c1 v ^ 2 - twoCh2 v := by
  unfold c2
  exact Int.mul_ediv_cancel' (c2_parity v)

private lemma hrr_formula (v w : K0P2) :
    2 * eulerP v w = rk v * twoCh2 w + rk w * twoCh2 v - 2 * c1 v * c1 w +
      3 * (rk v * c1 w - rk w * c1 v) + 2 * rk v * rk w := by
  rcases v with ⟨a1, b1, c1'⟩
  rcases w with ⟨a2, b2, c2'⟩
  unfold eulerP rk c1 twoCh2
  dsimp only
  ring

private lemma eulerP_self_eq (v : K0P2) : eulerP v v = rk v ^ 2 - bogomolov v := by
  have hc2 := two_mul_c2 v
  have hh := hrr_formula v v
  unfold bogomolov
  have h2 : 2 * eulerP v v = 2 * (rk v ^ 2 - (2 * rk v * c2 v - (rk v - 1) * c1 v ^ 2)) := by
    linear_combination hh + 2 * rk v * hc2
  linarith

private lemma serre_duality (v w : K0P2) : eulerP v w = eulerP w (serreTwist v) := by
  rcases v with ⟨a1, b1, c1'⟩
  rcases w with ⟨a2, b2, c2'⟩
  unfold eulerP serreTwist
  dsimp only
  ring

private lemma eulerP_exc_eq_rat (rF c1F c2F : ℤ) (hrF : 0 < rF)
    (hF_exc : rF ^ 2 + (rF - 1) * c1F ^ 2 - 2 * rF * c2F = 1)
    (v : K0P2) (hr : 0 < rk v) (heul : eulerP v v = 0)
    (F : K0P2) (hFr : rk F = rF) (hFc1 : c1 F = c1F) (hFc2 : c2 F = c2F) :
    let μ : ℚ := (c1 v : ℚ) / (rk v : ℚ)
    let μF : ℚ := (c1F : ℚ) / (rF : ℚ)
    ((eulerP F v : ℚ) = (rF : ℚ) * (rk v : ℚ) * (((μ - μF) * (μ - μF + 3) + 1 / (rF : ℚ) ^ 2) / 2)) ∧
    ((eulerP v F : ℚ) = (rF : ℚ) * (rk v : ℚ) * (((μF - μ) * (μF - μ + 3) + 1 / (rF : ℚ) ^ 2) / 2)) := by
  have hrQ : (rk v : ℚ) ≠ 0 := by positivity
  have hrFQ : (rF : ℚ) ≠ 0 := by positivity
  have hv_self : (rk v) ^ 2 + (rk v - 1) * (c1 v) ^ 2 - 2 * rk v * c2 v = 0 := by
    have h := eulerP_self_eq v
    rw [heul] at h; unfold bogomolov at h; linarith
  have hv_2ch : (twoCh2 v : ℚ) = (c1 v : ℚ) ^ 2 - 2 * (c2 v : ℚ) := by
    have h := two_mul_c2 v
    have hq : (2 : ℚ) * c2 v = (c1 v : ℚ) ^ 2 - twoCh2 v := by exact_mod_cast h
    linarith
  have hF_2ch : (twoCh2 F : ℚ) = (c1F : ℚ) ^ 2 - 2 * (c2F : ℚ) := by
    have h := two_mul_c2 F
    rw [hFc1, hFc2] at h
    have hq : (2 : ℚ) * c2F = (c1F : ℚ) ^ 2 - twoCh2 F := by exact_mod_cast h
    linarith
  have hv_selfQ : (rk v : ℚ) ^ 2 + ((rk v : ℚ) - 1) * (c1 v : ℚ) ^ 2 - 2 * (rk v : ℚ) * (c2 v : ℚ) = 0 := by
    exact_mod_cast hv_self
  have hF_excQ : (rF : ℚ) ^ 2 + ((rF : ℚ) - 1) * (c1F : ℚ) ^ 2 - 2 * (rF : ℚ) * (c2F : ℚ) = 1 := by
    exact_mod_cast hF_exc
  have h1 : (2 : ℚ) * (eulerP F v : ℚ) =
      (rk F : ℚ) * twoCh2 v + (rk v : ℚ) * twoCh2 F - 2 * c1 F * c1 v +
      3 * ((rk F : ℚ) * c1 v - (rk v : ℚ) * c1 F) + 2 * rk F * rk v := by
    exact_mod_cast hrr_formula F v
  have h2 : (2 : ℚ) * (eulerP v F : ℚ) =
      (rk v : ℚ) * twoCh2 F + (rk F : ℚ) * twoCh2 v - 2 * c1 v * c1 F +
      3 * ((rk v : ℚ) * c1 F - (rk F : ℚ) * c1 v) + 2 * rk v * rk F := by
    exact_mod_cast hrr_formula v F
  rw [hFr, hFc1, hv_2ch, hF_2ch] at h1 h2
  have hred_v : (rk v : ℚ) * ((c1 v : ℚ) ^ 2 - 2 * c2 v) = (c1 v : ℚ) ^ 2 - (rk v : ℚ) ^ 2 := by
    linarith [hv_selfQ]
  have hred_F : (rF : ℚ) * ((c1F : ℚ) ^ 2 - 2 * c2F) = (c1F : ℚ) ^ 2 + 1 - (rF : ℚ) ^ 2 := by
    linarith [hF_excQ]
  constructor
  · field_simp [hrQ, hrFQ]
    linear_combination (rk v : ℚ) * (rF : ℚ) * h1 + (rF : ℚ) ^ 2 * hred_v + (rk v : ℚ) ^ 2 * hred_F
  · field_simp [hrQ, hrFQ]
    linear_combination (rk v : ℚ) * (rF : ℚ) * h2 + (rF : ℚ) ^ 2 * hred_v + (rk v : ℚ) ^ 2 * hred_F

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_215644.main := by
  open OMA.S_mo_215644 in
  refine ⟨c2_parity, hrr_formula, eulerP_self_eq, serre_duality, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hrv
    have heq : eulerP v v = -(c1 v ^ 2) := by
      rw [eulerP_self_eq]; unfold bogomolov; rw [hrv]; ring
    refine ⟨heq, by rw [heq]; nlinarith [sq_nonneg (c1 v)], ?_, ?_⟩
    · rw [heq]; constructor <;> intro h
      · nlinarith [sq_nonneg (c1 v)]
      · rw [h]; norm_num
    · rw [heq]; constructor
      · intro h
        have hc1 : c1 v = 0 := by nlinarith [sq_nonneg (c1 v)]
        rcases v with ⟨a, b, c⟩
        unfold rk at hrv; unfold c1 at hc1; dsimp only at hrv hc1
        refine ⟨a, ?_⟩
        ext <;> dsimp only <;> omega
      · rintro ⟨n, rfl⟩; simp [c1]
  · intro v hr heul
    have hb : bogomolov v = rk v ^ 2 := by linarith [eulerP_self_eq v]
    refine ⟨hb, ?_⟩
    unfold bogomolov at hb
    exact ⟨rk v + c1 v ^ 2 - 2 * c2 v, by linarith⟩
  · rintro ⟨v, hrv, heul⟩
    have hb : bogomolov v = rk v ^ 2 := by linarith [eulerP_self_eq v]
    unfold bogomolov at hb; rw [hrv] at hb
    omega
  · intro v hr hsf hodd heul
    have hdvd : rk v ∣ c1 v ^ 2 := by
      have hb : bogomolov v = rk v ^ 2 := by linarith [eulerP_self_eq v]
      unfold bogomolov at hb
      exact ⟨rk v + c1 v ^ 2 - 2 * c2 v, by linarith⟩
    have hdvd1 : rk v ∣ c1 v := by
      let g : ℤ := (Int.gcd (rk v) (c1 v) : ℤ)
      have hg_pos : 0 < g := by
        have hne : Int.gcd (rk v) (c1 v) ≠ 0 := fun hz => by
          have := (Int.gcd_eq_zero_iff.mp hz).1; omega
        exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hg_r : g ∣ rk v := Int.gcd_dvd_left (rk v) (c1 v)
      have hg_c : g ∣ c1 v := Int.gcd_dvd_right (rk v) (c1 v)
      rcases hg_r with ⟨r', hr'⟩
      rcases hg_c with ⟨c', hc'⟩
      have hcop : IsCoprime r' c' := by
        have hnat : Nat.Coprime r'.natAbs c'.natAbs := by
          let d := Nat.gcd r'.natAbs c'.natAbs
          have hd_r : (d : ℤ) ∣ r' := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
          have hd_c : (d : ℤ) ∣ c' := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
          have hgd_r : g * (d : ℤ) ∣ rk v := by rw [hr']; exact mul_dvd_mul_left g hd_r
          have hgd_c : g * (d : ℤ) ∣ c1 v := by rw [hc']; exact mul_dvd_mul_left g hd_c
          have hgd_gcd : g * (d : ℤ) ∣ g * 1 := by
            rw [mul_one]
            have h1 : Int.gcd (rk v) (c1 v) * d ∣ (rk v).natAbs := by
              simpa [g, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hgd_r
            have h2 : Int.gcd (rk v) (c1 v) * d ∣ (c1 v).natAbs := by
              simpa [g, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hgd_c
            have h3 : Int.gcd (rk v) (c1 v) * d ∣ Int.gcd (rk v) (c1 v) := Nat.dvd_gcd h1 h2
            exact by simpa [g, Int.natCast_mul] using Int.natCast_dvd_natCast.mpr h3
          have hd_one : (d : ℤ) ∣ 1 := (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp hgd_gcd
          exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_one)
        exact Int.isCoprime_iff_nat_coprime.mpr hnat
      have hr'_dvd : r' ∣ g := by
        have h1 : g * r' ∣ g * (g * c' ^ 2) := by
          rw [← hr']; simpa [hc', pow_two, mul_assoc, mul_left_comm, mul_comm] using hdvd
        have h2 : r' ∣ g * c' ^ 2 := (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp h1
        exact hcop.pow_right.dvd_of_dvd_mul_right h2
      have hunit : IsUnit r' := hsf r' (by
        rw [hr']; exact mul_dvd_mul hr'_dvd dvd_rfl)
      have hr'_eq : r' = 1 := by
        rcases Int.isUnit_iff.mp hunit with h | h
        · exact h
        · exfalso; rw [h] at hr'; linarith
      rw [hr', hr'_eq, mul_one]; exact ⟨c', hc'⟩
    rcases hdvd1 with ⟨t, ht⟩
    have hb : bogomolov v = rk v ^ 2 := by linarith [eulerP_self_eq v]
    unfold bogomolov at hb
    rw [ht] at hb
    have hmod : 2 * c2 v - rk v = (rk v - 1) * rk v * t ^ 2 := by
      have : rk v * (2 * c2 v - rk v) = rk v * ((rk v - 1) * rk v * t ^ 2) := by linarith
      exact mul_left_cancel₀ (by omega) this
    have hev : Even (rk v) := by
      have hprod2 : 2 ∣ (rk v - 1) * rk v := by
        rcases Int.even_or_odd (rk v) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(rk v - 1) * k, by rw [hk]; ring⟩
        · exact ⟨k * rk v, by rw [hk]; ring⟩
      have h3 : 2 ∣ (rk v - 1) * rk v * t ^ 2 := dvd_mul_of_dvd_left hprod2 _
      rw [← hmod] at h3
      have h4 := dvd_sub ⟨c2 v, rfl⟩ h3
      exact even_iff_two_dvd.mpr (by simpa using h4)
    exact (Int.not_even_iff_odd.mpr hodd) hev
  · intro v hr hc1
    have hb_iff : eulerP v v = 0 ↔ 2 * rk v * c2 v = rk v ^ 2 := by
      rw [eulerP_self_eq]; unfold bogomolov; rw [hc1]; simp; constructor <;> intro h <;> linarith
    constructor
    · rw [hb_iff]; constructor
      · intro h
        have h2 : 2 * c2 v = rk v := by nlinarith
        exact ⟨c2 v, by omega, by omega, rfl⟩
      · rintro ⟨m, _, hrk, hc2⟩; rw [hrk, hc2]; ring
    · intro heul
      have hch := eulerP_exc_eq_rat 1 0 0 (by norm_num) (by norm_num) v hr heul classO
        (by decide) (by decide) (by decide)
      have hq : (eulerP classO v : ℚ) = (rk v : ℚ) / 2 := by
        have := hch.1; simp [hc1] at this; linarith
      have hrQ : (0 : ℚ) < (rk v : ℚ) := by exact_mod_cast hr
      exact_mod_cast (show (0 : ℚ) < (eulerP classO v : ℚ) by rw [hq]; linarith)
  · intro v hr h2c1
    have hb_iff : eulerP v v = 0 ↔ 2 * c2 v = rk v + (rk v - 1) * c1 v ^ 2 / rk v ∧ rk v ∣ (rk v - 1) * c1 v ^ 2 := by
      rw [eulerP_self_eq]; unfold bogomolov
      constructor
      · intro h
        have hd : rk v ∣ (rk v - 1) * c1 v ^ 2 := ⟨2 * c2 v - rk v, by linarith⟩
        refine ⟨?_, hd⟩
        have hmul : rk v * (2 * c2 v) = rk v * (rk v + (rk v - 1) * c1 v ^ 2 / rk v) := by
          rw [mul_add, Int.mul_ediv_cancel' hd]; linarith
        exact mul_left_cancel₀ (by omega) hmul
      · rintro ⟨heq, hd⟩
        have hmul := congr_arg (rk v * ·) heq
        rw [mul_add, Int.mul_ediv_cancel' hd] at hmul
        linarith
    constructor
    · constructor
      · intro heul
        have h := eulerP_self_eq v; rw [heul] at h; unfold bogomolov at h
        have h8 : 8 * c2 v = 4 * rk v + (rk v - 1) * rk v := by
          have : 4 * (rk v ^ 2) = 4 * (2 * rk v * c2 v - (rk v - 1) * c1 v ^ 2) := by linarith
          have hc1sq : 4 * c1 v ^ 2 = rk v ^ 2 := by nlinarith
          nlinarith
        have h4 : 4 ∣ c1 v := by
          have hr_eq : rk v = -2 * c1 v := by omega
          rw [hr_eq] at h8
          have hq8 : 4 * c1 v ^ 2 - 6 * c1 v = 8 * c2 v := by linarith
          have hev_c : 2 ∣ c1 v := by
            have h3 : 4 ∣ 6 * c1 v := ⟨c1 v ^ 2 - 2 * c2 v, by linarith⟩
            rcases h3 with ⟨u, hu⟩
            exact ⟨2 * c1 v - u, by omega⟩
          rcases hev_c with ⟨k, hk⟩
          rw [hk] at hq8
          have hk2 : 2 ∣ k := by
            exact ⟨2 * k ^ 2 - k - c2 v, by linarith⟩
          rcases hk2 with ⟨m, hm⟩
          exact ⟨m, by omega⟩
        rcases h4 with ⟨m', hm'⟩
        let m := -m'
        have hc1_eq : c1 v = -4 * m := by omega
        have hr_eq : rk v = 8 * m := by omega
        have hc2_eq : c2 v = 8 * m ^ 2 + 3 * m := by
          rw [hr_eq] at h8; nlinarith
        exact ⟨m, by omega, hr_eq, hc1_eq, hc2_eq⟩
      · rintro ⟨m, hm, hrk, hc1, hc2⟩
        rw [eulerP_self_eq]; unfold bogomolov; rw [hrk, hc1, hc2]; ring
    · intro heul
      have hch := eulerP_exc_eq_rat 2 (-1) 1 (by norm_num) (by norm_num) v hr heul classOmega1
        (by decide) (by decide) (by decide)
      have hmu : (c1 v : ℚ) / (rk v : ℚ) = -1 / 2 := by
        have hrQ : (rk v : ℚ) ≠ 0 := by positivity
        have hq : 2 * (c1 v : ℚ) = -(rk v : ℚ) := by exact_mod_cast h2c1
        field_simp [hrQ]; linarith
      have hpos : (eulerP classOmega1 v : ℚ) = (rk v : ℚ) / 4 := by
        have := hch.1; simp only [hmu] at this; linarith
      have hrQ : (0 : ℚ) < (rk v : ℚ) := by exact_mod_cast hr
      exact_mod_cast (show (0 : ℚ) < (eulerP classOmega1 v : ℚ) by rw [hpos]; linarith)
  · intro v hr heul
    have hO := eulerP_exc_eq_rat 1 0 0 (by norm_num) (by norm_num) v hr heul classO
      (by decide) (by decide) (by decide)
    have hOm1 := eulerP_exc_eq_rat 1 (-1) 0 (by norm_num) (by norm_num) v hr heul classOm1
      (by decide) (by decide) (by decide)
    have hOmega := eulerP_exc_eq_rat 2 (-1) 1 (by norm_num) (by norm_num) v hr heul classOmega1
      (by decide) (by decide) (by decide)
    have hrQ : (0 : ℚ) < (rk v : ℚ) := by exact_mod_cast hr
    refine ⟨?_, ?_, ?_⟩
    · intro hmu
      have ⟨hl, hu⟩ := abs_lt.mp hmu
      by_cases hge : 0 ≤ (c1 v : ℚ) / (rk v : ℚ)
      · left
        have hpos : (0 : ℚ) < (((c1 v : ℚ) / (rk v : ℚ) - 0) * ((c1 v : ℚ) / (rk v : ℚ) - 0 + 3) + 1 / 1 ^ 2) / 2 := by nlinarith
        exact_mod_cast (show (0 : ℚ) < (eulerP classO v : ℚ) by rw [hO.1]; nlinarith)
      · right
        have hpos : (0 : ℚ) < ((0 - (c1 v : ℚ) / (rk v : ℚ)) * (0 - (c1 v : ℚ) / (rk v : ℚ) + 3) + 1 / 1 ^ 2) / 2 := by nlinarith
        exact_mod_cast (show (0 : ℚ) < (eulerP v classO : ℚ) by rw [hO.2]; nlinarith)
    · intro hmu
      have ⟨hl, hu⟩ := abs_lt.mp hmu
      by_cases hge : 0 ≤ (c1 v : ℚ) / (rk v : ℚ) + 1
      · left
        have hpos : (0 : ℚ) < (((c1 v : ℚ) / (rk v : ℚ) - (-1) / 1) * ((c1 v : ℚ) / (rk v : ℚ) - (-1) / 1 + 3) + 1 / 1 ^ 2) / 2 := by nlinarith
        exact_mod_cast (show (0 : ℚ) < (eulerP classOm1 v : ℚ) by rw [hOm1.1]; nlinarith)
      · right
        have hpos : (0 : ℚ) < (((-1) / 1 - (c1 v : ℚ) / (rk v : ℚ)) * ((-1) / 1 - (c1 v : ℚ) / (rk v : ℚ) + 3) + 1 / 1 ^ 2) / 2 := by nlinarith
        exact_mod_cast (show (0 : ℚ) < (eulerP v classOm1 : ℚ) by rw [hOm1.2]; nlinarith)
    · intro hmu
      have ⟨hl, hu⟩ := abs_lt.mp hmu
      by_cases hge : 0 ≤ (c1 v : ℚ) / (rk v : ℚ) + 1 / 2
      · left
        have hpos : (0 : ℚ) < (((c1 v : ℚ) / (rk v : ℚ) - (-1) / 2) * ((c1 v : ℚ) / (rk v : ℚ) - (-1) / 2 + 3) + 1 / 2 ^ 2) / 2 := by nlinarith
        exact_mod_cast (show (0 : ℚ) < (eulerP classOmega1 v : ℚ) by rw [hOmega.1]; nlinarith)
      · right
        have hpos : (0 : ℚ) < (((-1) / 2 - (c1 v : ℚ) / (rk v : ℚ)) * ((-1) / 2 - (c1 v : ℚ) / (rk v : ℚ) + 3) + 1 / 2 ^ 2) / 2 := by nlinarith
        exact_mod_cast (show (0 : ℚ) < (eulerP v classOmega1 : ℚ) by rw [hOmega.2]; nlinarith)
  · decide
