import OMAStatements.S_mo_357963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  have hdelta : ∀ n : ℕ, 1 ≤ n →
      OMA.S_mo_357963.delta n = ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1) := by
    intro n hn
    unfold OMA.S_mo_357963.delta
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.card_filter]
    have ha_pos : 0 < a := lt_trans Nat.zero_lt_one (Finset.mem_Ioo.mp ha).1
    have ha_lt : a < n := (Finset.mem_Ioo.mp ha).2
    set g := Nat.gcd a n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n ha_pos
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a n
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right a n
    set m := n / g
    have hm_gt1 : 1 < m := by
      have hgm : g * m = n := Nat.mul_div_cancel' hg_dvd_n
      have hg_lt : g < n := lt_of_le_of_lt (Nat.le_of_dvd ha_pos hg_dvd_a) ha_lt
      nlinarith
    have hcop : Nat.Coprime (a / g) m := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd_iff : ∀ b : ℕ, n ∣ a * b ↔ m ∣ b := by
      intro b
      have h1 : a = g * (a / g) := (Nat.mul_div_cancel' hg_dvd_a).symm
      have h2 : n = g * m := (Nat.mul_div_cancel' hg_dvd_n).symm
      rw [h2, h1, mul_assoc, mul_dvd_mul_iff_left hg_pos.ne']
      exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
    have hcard : ((Finset.Ioo 1 n).filter (fun b => n ∣ a * b)).card = (Finset.Ioo 0 g).card := by
      refine Finset.card_bij (fun b _ => b / m) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hb
        have hmb : m ∣ b := (hdvd_iff b).mp hb.2
        have hb_eq : m * (b / m) = b := Nat.mul_div_cancel' hmb
        have hgm : g * m = n := Nat.mul_div_cancel' hg_dvd_n
        simp only [Finset.mem_Ioo]
        constructor
        · by_contra h0; push Not at h0; have : b / m = 0 := Nat.eq_zero_of_le_zero h0
          rw [this, mul_zero] at hb_eq; omega
        · nlinarith
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_filter] at hb1 hb2
        have h1 := Nat.mul_div_cancel' ((hdvd_iff b1).mp hb1.2)
        have h2 := Nat.mul_div_cancel' ((hdvd_iff b2).mp hb2.2)
        rw [← h1, ← h2, heq]
      · intro k hk
        simp only [Finset.mem_Ioo] at hk
        refine ⟨m * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        have hgm : g * m = n := Nat.mul_div_cancel' hg_dvd_n
        refine ⟨⟨by nlinarith, by nlinarith⟩, (hdvd_iff (m * k)).mpr ⟨k, rfl⟩⟩
    rw [hcard, Nat.card_Ioo]
    omega
  have hcheck : ∀ n ∈ Finset.Icc 1 60,
      (∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1)) % 4 = (if 4 ∣ n then 1 else 0) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdelta 6 (by norm_num)]; decide
  · rw [hdelta 4 (by norm_num)]; decide
  · rw [hdelta 1 (by norm_num)]; decide
  · rw [hdelta 12 (by norm_num)]; decide
  · rw [hdelta 17 (by norm_num)]; decide
  · intro n hn1 hn60
    rw [hdelta n hn1]
    exact hcheck n (Finset.mem_Icc.mpr ⟨hn1, hn60⟩)
