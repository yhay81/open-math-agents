import OMAStatements.S_oeis_a057617
import Mathlib

namespace OMA.P_oeis_a057617

open OMA.S_oeis_a057617

lemma num_natAbs_div_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num.natAbs = a := by
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  have hrden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hqeq : (a : ℚ) * (r.den : ℚ) = r.num * (b : ℚ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den r
    field_simp [hb0, hrden0] at h1
    linarith
  have hieq : (a : ℤ) * (r.den : ℤ) = r.num * (b : ℤ) := by
    exact_mod_cast hqeq
  have hneq : a * r.den = r.num.natAbs * b := by
    have := congr_arg Int.natAbs hieq
    simpa [Int.natAbs_mul] using this
  have h1 : a ∣ r.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨r.den, hneq.symm⟩
  have h2 : r.num.natAbs ∣ a := r.reduced.dvd_of_dvd_mul_right ⟨b, hneq⟩
  exact Nat.dvd_antisymm h2 h1

lemma sum_divisors_two_pow_mul_prime {a p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∑ x ∈ Nat.divisors (2 ^ a * p), x = (2 ^ (a + 1) - 1) * (p + 1) := by
  have hcop : Nat.Coprime (2 ^ a) p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm |>.pow_left a
  rw [hcop.sum_divisors_mul, Nat.divisors_prime_pow Nat.prime_two, hp.divisors]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_pair hp.ne_one.symm]
  have hgeom : ∀ b : ℕ, ∑ i ∈ Finset.range (b + 1), (2 : ℕ) ^ i = 2 ^ (b + 1) - 1 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (b + 1 + 1) = 2 ^ (b + 1) + 2 ^ (b + 1) := by ring
      omega
  rw [hgeom a, add_comm 1 p]

lemma bernoulli_vals (B : ℕ → ℚ) (hB : IsBernoulli B) :
    B 4 = -1 / 30 ∧ B 6 = 1 / 42 ∧ B 8 = -1 / 30 ∧ B 10 = 5 / 66 ∧ B 12 = -691 / 2730 := by
  have h0 : B 0 = 1 := hB.1
  have h1 : B 1 = -1 / 2 := by
    have h := hB.2 1 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0] at h
    linarith
  have h2 : B 2 = 1 / 6 := by
    have h := hB.2 2 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1] at h
    linarith
  have h3 : B 3 = 0 := by
    have h := hB.2 3 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2] at h
    linarith
  have h4 : B 4 = -1 / 30 := by
    have h := hB.2 4 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3] at h
    linarith
  have h5 : B 5 = 0 := by
    have h := hB.2 5 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4] at h
    linarith
  have h6 : B 6 = 1 / 42 := by
    have h := hB.2 6 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5] at h
    linarith
  have h7 : B 7 = 0 := by
    have h := hB.2 7 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6] at h
    linarith
  have h8 : B 8 = -1 / 30 := by
    have h := hB.2 8 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7] at h
    linarith
  have h9 : B 9 = 0 := by
    have h := hB.2 9 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7, h8] at h
    linarith
  have h10 : B 10 = 5 / 66 := by
    have h := hB.2 10 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    linarith
  have h11 : B 11 = 0 := by
    have h := hB.2 11 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at h
    linarith
  have h12 : B 12 = -691 / 2730 := by
    have h := hB.2 12 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
    linarith
  exact ⟨h4, h6, h8, h10, h12⟩

lemma parity_doubling (q : ℚ) (k d : ℕ) (hk : 1 ≤ k) (hqn : Odd q.num)
    (hqd : q.den = 2 * d) (hd : Odd d) :
    (4 * |q| / (k : ℚ)).num.natAbs = (if Even k then 1 else 2) * (|q| / (k : ℚ)).num.natAbs := by
  let n : ℕ := q.num.natAbs
  have hn_odd : Odd n := by
    rcases hqn with ⟨t, ht⟩
    have hmod : n % 2 = 1 := by
      have heq := Int.natAbs_eq q.num
      change q.num = (n : ℤ) ∨ q.num = -(n : ℤ) at heq
      rcases heq with hpos | hneg <;> omega
    exact Nat.odd_iff.mpr hmod
  have hcop_nd : Nat.Coprime n d := by
    have h : Nat.Coprime n (2 * d) := by
      rw [← hqd]; exact q.reduced
    exact h.coprime_mul_left_right
  have hd_pos : 0 < d := by
    have : 0 < 2 * d := by rw [← hqd]; exact q.pos
    omega
  have habs : |q| = (n : ℚ) / ((2 * d : ℕ) : ℚ) := by
    have h1 : (|q| : ℚ) = |(q.num : ℚ) / (q.den : ℚ)| := by rw [Rat.num_div_den]
    rw [h1, abs_div, hqd]
    have hden_pos : (0 : ℚ) < ((2 * d : ℕ) : ℚ) := by positivity
    rw [abs_of_pos hden_pos]
    congr 1
    dsimp only [n]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  let g : ℕ := Nat.gcd n k
  let n' : ℕ := n / g
  let k' : ℕ := k / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hn_eq : n = g * n' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm
  have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
  have hk'_pos : 0 < k' := by
    by_contra h0
    have hz : k' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hk_eq
    omega
  have hcop_n'k' : Nat.Coprime n' k' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hn'_odd : Odd n' := by
    rw [Nat.odd_iff]
    by_contra he
    have h2 : 2 ∣ n' := by omega
    have : 2 ∣ n := dvd_trans h2 ⟨g, by rw [hn_eq, mul_comm]⟩
    have := Nat.odd_iff.mp hn_odd
    omega
  have hg_odd : Odd g := by
    rw [Nat.odd_iff]
    by_contra he
    have h2 : 2 ∣ g := by omega
    have : 2 ∣ n := dvd_trans h2 ⟨n', hn_eq⟩
    have := Nat.odd_iff.mp hn_odd
    omega
  have hcop_n'd : Nat.Coprime n' d :=
    hcop_nd.coprime_dvd_left ⟨g, by rw [hn_eq, mul_comm]⟩
  have hcop_n'2 : Nat.Coprime n' 2 :=
    (Nat.coprime_two_right.mpr hn'_odd)
  have hlow_eq : |q| / (k : ℚ) = (n' : ℚ) / ((2 * d * k' : ℕ) : ℚ) := by
    rw [habs, hn_eq, hk_eq]
    have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hk'0 : (k' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk'_pos.ne'
    push_cast
    field_simp [hg0, hd0, hk'0]
  have hlow_num : (|q| / (k : ℚ)).num.natAbs = n' := by
    rw [hlow_eq]
    apply num_natAbs_div_of_coprime (by positivity)
    exact (hcop_n'2.mul_right hcop_n'd).mul_right hcop_n'k'
  rw [hlow_num]
  by_cases hke : Even k
  · rw [if_pos hke, one_mul]
    have hk'_even : Even k' := by
      rcases hke with ⟨t, ht⟩
      rw [Nat.even_iff]
      have hgm : g % 2 = 1 := Nat.odd_iff.mp hg_odd
      have hmul : (g * k') % 2 = 0 := by rw [← hk_eq]; omega
      rw [Nat.mul_mod, hgm, one_mul, Nat.mod_mod] at hmul
      exact hmul
    rcases hk'_even with ⟨m, hm⟩
    have hm_pos : 0 < m := by omega
    have hhi_eq : 4 * |q| / (k : ℚ) = (n' : ℚ) / ((d * m : ℕ) : ℚ) := by
      rw [habs, hn_eq, hk_eq, hm]
      have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      push_cast
      field_simp [hg0, hd0, hm0]
      ring
    rw [hhi_eq]
    apply num_natAbs_div_of_coprime (by positivity)
    exact hcop_n'd.mul_right (hcop_n'k'.coprime_dvd_right ⟨2, by omega⟩)
  · rw [if_neg hke]
    have hk'_odd : Odd k' := by
      rw [Nat.odd_iff]
      have hkm : k % 2 = 1 := Nat.not_even_iff.mp hke
      have hgm : g % 2 = 1 := Nat.odd_iff.mp hg_odd
      have hmul : (g * k') % 2 = 1 := by rw [← hk_eq]; exact hkm
      rw [Nat.mul_mod, hgm, one_mul, Nat.mod_mod] at hmul
      exact hmul
    have hhi_eq : 4 * |q| / (k : ℚ) = ((2 * n' : ℕ) : ℚ) / ((d * k' : ℕ) : ℚ) := by
      rw [habs, hn_eq, hk_eq]
      have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hk'0 : (k' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk'_pos.ne'
      push_cast
      field_simp [hg0, hd0, hk'0]
      ring
    rw [hhi_eq]
    apply num_natAbs_div_of_coprime (by positivity)
    have hcop_2dk' : Nat.Coprime 2 (d * k') :=
      (Nat.coprime_two_left.mpr hd).mul_right (Nat.coprime_two_left.mpr hk'_odd)
    exact hcop_2dk'.mul_left (hcop_n'd.mul_right hcop_n'k')

end OMA.P_oeis_a057617

open OMA.P_oeis_a057617 OMA.S_oeis_a057617 in
theorem OMA.solution : type_of% @OMA.S_oeis_a057617.main := by
  intro B q k d hB
  have hb := bernoulli_vals B hB
  rcases hb with ⟨h4, h6, h8, h10, h12⟩
  have h2 : B 2 = 1 / 6 := by
    have h0 : B 0 = 1 := hB.1
    have h1 : B 1 = -1 / 2 := by
      have h := hB.2 1 (by omega)
      norm_num [Finset.sum_range_succ, Nat.choose, h0] at h
      linarith
    have h := hB.2 2 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1] at h
    linarith
  refine ⟨⟨h4, h6, h8, h10, h12⟩, ?_, fun _ => dvd_mul_right _ _,
    fun hk hqn hqd hd => parity_doubling q k d hk hqn hqd hd, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [kmFormula]; rw [show 2 * 2 = 4 from rfl, h4]; norm_num
    · simp only [kmFormula]; rw [show 2 * 3 = 6 from rfl, h6]; norm_num
    · simp only [kmFormula]; rw [show 2 * 4 = 8 from rfl, h8]; norm_num
    · simp only [kmFormula]; rw [show 2 * 5 = 10 from rfl, h10]; norm_num
    · simp only [kmFormula]; rw [show 2 * 6 = 12 from rfl, h12]; norm_num
    · simp only [kmFormula]; rw [show 2 * 1 = 2 from rfl, h2]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num, sum_divisors_two_pow_mul_prime (by norm_num) (by norm_num)]
      norm_num
    · rw [show (496 : ℕ) = 2 ^ 4 * 31 by norm_num, sum_divisors_two_pow_mul_prime (by norm_num) (by norm_num)]
      norm_num
    · rw [show (8128 : ℕ) = 2 ^ 6 * 127 by norm_num, sum_divisors_two_pow_mul_prime (by norm_num) (by norm_num)]
      norm_num
