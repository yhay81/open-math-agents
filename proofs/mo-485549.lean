import OMAStatements.S_mo_485549
import Mathlib

namespace OMA.S_mo_485549_P

open OMA.S_mo_485549

private lemma dig_eq_zero_or_seven (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig
  split_ifs <;> simp

private lemma dig_le_seven (j : ℕ) : dig j ≤ 7 := by
  rcases dig_eq_zero_or_seven j with h | h <;> omega

private lemma summable_term : Summable (fun j : ℕ => (dig j : ℝ) / 10 ^ (j + 1)) := by
  have hgeom : Summable (fun j : ℕ => (7 / 10 : ℝ) * ((1 / 10 : ℝ) ^ j)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine hgeom.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
  have hd : (dig j : ℝ) ≤ 7 := by exact_mod_cast dig_le_seven j
  have : (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ j = 7 / 10 ^ (j + 1) := by
    rw [one_div_pow, pow_succ]; ring
  rw [this]
  exact div_le_div_of_nonneg_right hd (by positivity)

private lemma x_mul_pow_floor (M : ℕ) (hM : 1 ≤ M) :
    ⌊x * (10 : ℝ) ^ M⌋ = (∑ j ∈ Finset.range M, dig j * 10 ^ (M - 1 - j) : ℕ) := by
  let S : ℕ := ∑ j ∈ Finset.range M, dig j * 10 ^ (M - 1 - j)
  have hsplit : x = (∑ j ∈ Finset.range M, (dig j : ℝ) / 10 ^ (j + 1)) +
      ∑' k : ℕ, (dig (M + k) : ℝ) / 10 ^ (M + k + 1) := by
    simpa [x, add_comm] using (summable_term.sum_add_tsum_nat_add M).symm
  have hhead : (∑ j ∈ Finset.range M, (dig j : ℝ) / 10 ^ (j + 1)) * (10 : ℝ) ^ M = (S : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
    have hexp : M = (M - 1 - j) + (j + 1) := by omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpowM : (10 : ℝ) ^ M = (10 : ℝ) ^ (M - 1 - j) * (10 : ℝ) ^ (j + 1) := by
      rw [← pow_add]; congr 1
    rw [hpowM]
    have hne : (10 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp [hne]
  have htail_nn : 0 ≤ (∑' k : ℕ, (dig (M + k) : ℝ) / 10 ^ (M + k + 1)) * (10 : ℝ) ^ M := by
    refine mul_nonneg (tsum_nonneg fun k => by positivity) (by positivity)
  have htail_lt : (∑' k : ℕ, (dig (M + k) : ℝ) / 10 ^ (M + k + 1)) * (10 : ℝ) ^ M < 1 := by
    have hgeom : Summable (fun k : ℕ => (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_tail : Summable (fun k : ℕ => (dig (M + k) : ℝ) / 10 ^ (M + k + 1) * (10 : ℝ) ^ M) :=
      (summable_term.comp_injective (add_right_injective M)).mul_right _
    have hle : ∑' k : ℕ, (dig (M + k) : ℝ) / 10 ^ (M + k + 1) * (10 : ℝ) ^ M ≤
        ∑' k : ℕ, (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ k := by
      refine hs_tail.tsum_le_tsum (fun k => ?_) hgeom
      have hd : (dig (M + k) : ℝ) ≤ 7 := by exact_mod_cast dig_le_seven (M + k)
      have hterm : (dig (M + k) : ℝ) / 10 ^ (M + k + 1) * (10 : ℝ) ^ M =
          (dig (M + k) : ℝ) / 10 ^ (k + 1) := by
        rw [show M + k + 1 = M + (k + 1) by omega, pow_add]
        have hne : (10 : ℝ) ^ M ≠ 0 := by positivity
        field_simp [hne]
      rw [hterm, one_div_pow, pow_succ]
      have : (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ k) = 7 / ((10 : ℝ) ^ k * 10) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hd (by positivity)
    have hval : ∑' k : ℕ, (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ k = 7 / 9 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← tsum_mul_right]
    linarith
  have hxM : x * (10 : ℝ) ^ M = (S : ℝ) +
      (∑' k : ℕ, (dig (M + k) : ℝ) / 10 ^ (M + k + 1)) * (10 : ℝ) ^ M := by
    rw [hsplit, add_mul, hhead]
  exact Int.floor_eq_iff.mpr ⟨by rw [Int.cast_natCast, hxM]; linarith,
    by rw [Int.cast_natCast, hxM]; linarith⟩

private lemma digit_ne_one (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : digit (10 ^ n) x i ≠ 1 := by
  unfold digit
  have hM : 1 ≤ n * (i + 1) := Nat.mul_pos hn (Nat.succ_pos i)
  have hpow : ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = (10 : ℝ) ^ (n * (i + 1)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [hpow, x_mul_pow_floor (n * (i + 1)) hM, Int.toNat_natCast]
  have hdvd : 10 ∣ 10 ^ n := dvd_pow_self 10 (by omega : n ≠ 0)
  intro heq
  have hmod10 : (∑ j ∈ Finset.range (n * (i + 1)), dig j * 10 ^ (n * (i + 1) - 1 - j)) % 10 = 1 := by
    calc (∑ j ∈ Finset.range (n * (i + 1)), dig j * 10 ^ (n * (i + 1) - 1 - j)) % 10
        = ((∑ j ∈ Finset.range (n * (i + 1)), dig j * 10 ^ (n * (i + 1) - 1 - j)) % 10 ^ n) % 10 :=
          (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = 1 % 10 := by rw [heq]
      _ = 1 := rfl
  have hlast : (∑ j ∈ Finset.range (n * (i + 1)), dig j * 10 ^ (n * (i + 1) - 1 - j)) % 10 =
      dig (n * (i + 1) - 1) % 10 := by
    have hEq : n * (i + 1) = (n * (i + 1) - 1) + 1 := (Nat.sub_add_cancel hM).symm
    conv_lhs => rw [hEq, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hsum_dvd : 10 ∣ ∑ j ∈ Finset.range (n * (i + 1) - 1), dig j * 10 ^ (n * (i + 1) - 1 - j) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj' : j < n * (i + 1) - 1 := Finset.mem_range.mp hj
      exact dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega : n * (i + 1) - 1 - j ≠ 0)) _
    rw [Nat.sub_self, pow_zero, mul_one, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hsum_dvd, zero_add, Nat.mod_mod]
  rw [hlast] at hmod10
  rcases dig_eq_zero_or_seven (n * (i + 1) - 1) with h0 | h7
  · rw [h0] at hmod10; norm_num at hmod10
  · rw [h7] at hmod10; norm_num at hmod10

end OMA.S_mo_485549_P

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn hnorm
  have h1lt : 1 < 10 ^ n := by
    calc 1 < 10 := by norm_num
      _ = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hlim := hnorm 1 (fun _ => 1) (fun _ => h1lt)
  have hzero : (fun N : ℕ =>
      (((Finset.range N).filter fun i => ∀ t : Fin 1, OMA.S_mo_485549.digit (10 ^ n) OMA.S_mo_485549.x (i + t) = 1).card : ℝ) / N) =
      fun _ => (0 : ℝ) := by
    funext N
    have hemp : ((Finset.range N).filter fun i => ∀ t : Fin 1, OMA.S_mo_485549.digit (10 ^ n) OMA.S_mo_485549.x (i + t) = 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hall
      exact OMA.S_mo_485549_P.digit_ne_one n hn i (by simpa using hall 0)
    rw [hemp]
    simp
  rw [hzero] at hlim
  have heq : (0 : ℝ) = 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hpos : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith
