import OMAStatements.S_mo_280175
import Mathlib

open OMA.S_mo_280175 Finset

private noncomputable def arctanPartial (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma hasDerivAt_arctanPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (arctanPartial N) (∑ k ∈ range N, (-t ^ 2) ^ k) t := by
  unfold arctanPartial
  have hterm : ∀ k ∈ range N,
      HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        ((-t ^ 2) ^ k) t := by
    intro k _
    have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) ((2 * k + 1 : ℝ) * t ^ (2 * k)) t :=
      (hasDerivAt_pow (2 * k + 1) t).congr_deriv (by push_cast; rfl)
    have h2 := (h1.const_mul ((-1 : ℝ) ^ k)).div_const (2 * k + 1 : ℝ)
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    refine h2.congr_deriv ?_
    rw [show (-t ^ 2 : ℝ) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) by
      rw [neg_eq_neg_one_mul, mul_pow, pow_mul]]
    field_simp [hne]
  exact HasDerivAt.fun_sum hterm

private lemma geom_sum_neg_sq (N : ℕ) (t : ℝ) :
    ∑ k ∈ range N, (-t ^ 2) ^ k = (1 - (-t ^ 2) ^ N) / (1 + t ^ 2) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [eq_div_iff hpos.ne']
  have h := geom_sum_mul (-t ^ 2) N
  linarith

private lemma arctan_bounds_even (N : ℕ) (hN : Even N) (x : ℝ) (hx : 0 ≤ x) :
    arctanPartial N x ≤ Real.arctan x ∧
      Real.arctan x ≤ arctanPartial N x + x ^ (2 * N + 1) / (2 * N + 1 : ℝ) := by
  have hrem_eq : ∀ t : ℝ, (1 : ℝ) / (1 + t ^ 2) - ∑ k ∈ range N, (-t ^ 2) ^ k =
      t ^ (2 * N) / (1 + t ^ 2) := by
    intro t
    rw [geom_sum_neg_sq]
    obtain ⟨m, rfl⟩ := hN
    have hpow : (-t ^ 2 : ℝ) ^ (m + m) = t ^ (2 * (m + m)) := by
      rw [show m + m = 2 * m by ring, pow_mul, neg_sq, ← pow_mul, ← pow_mul]
    rw [hpow]; ring
  have hlo : MonotoneOn (fun t : ℝ => Real.arctan t - arctanPartial N t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_arctan.sub (by
        unfold arctanPartial; fun_prop)).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPartial N t)).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun s : ℝ => Real.arctan s - arctanPartial N s)
          (1 / (1 + t ^ 2) - ∑ k ∈ range N, (-t ^ 2) ^ k) t :=
        (Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPartial N t)
      rw [hd.deriv, hrem_eq, pow_mul]
      positivity
  have hhi : AntitoneOn
      (fun t : ℝ => Real.arctan t - arctanPartial N t - t ^ (2 * N + 1) / (2 * N + 1 : ℝ))
      (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact ((Real.continuous_arctan.sub (by
        unfold arctanPartial; fun_prop)).sub (by fun_prop)).continuousOn
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ => Real.arctan s - arctanPartial N s)
          (1 / (1 + t ^ 2) - ∑ k ∈ range N, (-t ^ 2) ^ k) t :=
        (Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPartial N t)
      have hne : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have hp : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1)) ((2 * N + 1 : ℝ) * t ^ (2 * N)) t :=
        (hasDerivAt_pow (2 * N + 1) t).congr_deriv (by push_cast; rfl)
      have hd2 : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1) / (2 * N + 1 : ℝ)) (t ^ (2 * N)) t :=
        (hp.div_const (2 * N + 1 : ℝ)).congr_deriv (by field_simp [hne])
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ => Real.arctan s - arctanPartial N s)
          (1 / (1 + t ^ 2) - ∑ k ∈ range N, (-t ^ 2) ^ k) t :=
        (Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPartial N t)
      have hne : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have hp : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1)) ((2 * N + 1 : ℝ) * t ^ (2 * N)) t :=
        (hasDerivAt_pow (2 * N + 1) t).congr_deriv (by push_cast; rfl)
      have hd2 : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1) / (2 * N + 1 : ℝ)) (t ^ (2 * N)) t :=
        (hp.div_const (2 * N + 1 : ℝ)).congr_deriv (by field_simp [hne])
      have hd : HasDerivAt
          (fun s : ℝ => Real.arctan s - arctanPartial N s - s ^ (2 * N + 1) / (2 * N + 1 : ℝ))
          ((1 / (1 + t ^ 2) - ∑ k ∈ range N, (-t ^ 2) ^ k) - t ^ (2 * N)) t :=
        hd1.sub hd2
      rw [hd.deriv, hrem_eq]
      have hle : t ^ (2 * N) / (1 + t ^ 2) ≤ t ^ (2 * N) :=
        div_le_self (by rw [pow_mul]; positivity) (by nlinarith)
      linarith
  have h0 : arctanPartial N 0 = 0 := by simp [arctanPartial]
  constructor
  · have := hlo (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp only [Real.arctan_zero, h0, sub_zero] at this
    linarith
  · have := hhi (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp only [Real.arctan_zero, h0, sub_zero, zero_pow (Nat.succ_ne_zero _), zero_div] at this
    linarith

private lemma machin_pi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h3 : Real.arctan (1 / 239) + Real.arctan 1 = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h4 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  linarith

private lemma pi_bounds :
    (314159265358979323846264 : ℝ) / 10 ^ 23 < Real.pi ∧
      Real.pi < (314159265358979323846265 : ℝ) / 10 ^ 23 := by
  have h5 := arctan_bounds_even 18 (by decide) (1 / 5) (by norm_num)
  have h239 := arctan_bounds_even 6 (by decide) (1 / 239) (by norm_num)
  have hp5_lo : (314159265358979323846264 : ℝ) / 10 ^ 23 <
      16 * arctanPartial 18 (1 / 5) -
        4 * (arctanPartial 6 (1 / 239) + (1 / 239 : ℝ) ^ 13 / 13) := by
    norm_num [arctanPartial, Finset.sum_range_succ]
  have hp5_hi : 16 * (arctanPartial 18 (1 / 5) + (1 / 5 : ℝ) ^ 37 / 37) -
        4 * arctanPartial 6 (1 / 239) <
      (314159265358979323846265 : ℝ) / 10 ^ 23 := by
    norm_num [arctanPartial, Finset.sum_range_succ]
  rw [machin_pi]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_280175.main := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hinv_lo : (10 ^ 23 : ℝ) / 314159265358979323846265 < 1 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
    linarith
  have hinv_hi : 1 / Real.pi < (10 ^ 23 : ℝ) / 314159265358979323846264 := by
    rw [div_lt_div_iff₀ hpi_pos (by norm_num)]
    linarith
  have hs2_lo : (176776695296636881100211 : ℝ) / 125000000000000000000000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (176776695296636881100212 : ℝ) / 125000000000000000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs11_lo : (829156197588849962278733 : ℝ) / 250000000000000000000000 < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs11_hi : Real.sqrt 11 < (829156197588849962278734 : ℝ) / 250000000000000000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs19_lo : (4358898943540673552236981 : ℝ) / 1000000000000000000000000 < Real.sqrt 19 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs19_hi : Real.sqrt 19 < (4358898943540673552236982 : ℝ) / 1000000000000000000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs19_pos : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
  have hnum_pos : 0 < 1877581 - 869892 * Real.sqrt 2 := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold G190
    have hg_hi : (1877581 - 869892 * Real.sqrt 2) / (466578 * Real.sqrt 19) <
        (1877581 - 869892 * ((176776695296636881100211 : ℝ) / 125000000000000000000000)) /
        (466578 * ((4358898943540673552236981 : ℝ) / 1000000000000000000000000)) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · unfold G190
    have hg_lo :
        (1877581 - 869892 * ((176776695296636881100212 : ℝ) / 125000000000000000000000)) /
        (466578 * ((4358898943540673552236982 : ℝ) / 1000000000000000000000000)) <
        (1877581 - 869892 * Real.sqrt 2) / (466578 * Real.sqrt 19) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · unfold G253; linarith
  · unfold G253; linarith
  · unfold G58; linarith
  · unfold G58; linarith
