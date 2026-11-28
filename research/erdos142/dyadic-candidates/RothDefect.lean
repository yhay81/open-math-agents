import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! A sublinear, unbounded dyadic density deficit has unbounded square defect. -/

namespace Erdos142DyadicDensity

/-- Qualitative core of the coprime-product obstruction. -/
theorem square_defect_unbounded (D : ℕ → ℝ)
    (hunbounded : ∀ (B : ℝ) (K : ℕ), ∃ j ≥ K, B < D j)
    (hsublinear : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, D n ≤ ε * n)
    (C : ℝ) (K : ℕ) : ∃ j ≥ K, C < 2 * D j - D (2 * j) := by
  by_contra! hbad
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨j, hj, hd⟩ := hunbounded (B + 1) (max K 1)
  have hjK : K ≤ j := (le_max_left _ _).trans hj
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hjR : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have grow (m : ℕ) : (2 : ℝ) ^ m ≤ D (2 ^ m * j) - B := by
    induction m with
    | zero => simpa using (show 1 ≤ D j - B by linarith)
    | succ m ih =>
      have hpow : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow _ _ (by decide)
      have harg : K ≤ 2 ^ m * j := hjK.trans (by nlinarith)
      have hx := (hbad _ harg).trans (le_max_left C 0)
      have he : 2 ^ (m + 1) * j = 2 * (2 ^ m * j) := by ring
      rw [he, pow_succ]
      change 2 * D (2 ^ m * j) - D (2 * (2 ^ m * j)) ≤ B at hx
      linarith
  obtain ⟨N, hN⟩ := hsublinear (1 / (2 * j)) (by positivity)
  have hm : N ≤ (2 : ℕ) ^ N * j := by
    have ht := Nat.lt_two_pow_self (n := N)
    nlinarith
  have hs := hN _ hm
  push_cast at hs
  have he : (1 / (2 * (j : ℝ))) * ((2 : ℝ) ^ N * j) = 2 ^ N / 2 := by
    field_simp
  rw [he] at hs
  have hg := grow N
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  linarith

end Erdos142DyadicDensity
namespace Erdos142DyadicDensity

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The one-based interval in the upstream problem gives Mathlib's Roth number. -/
theorem r_three_eq_roth (N : ℕ) : r 3 N = rothNumberNat N := by
  classical
  apply le_antisymm
  · obtain ⟨S, hs, hf, hc⟩ := exists_maximizer (k := 3) (by decide) N
    have forbid {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hlt : x < y)
        (he : x + z = y + y) : False := by
      apply (apFree_iff (k := 3) (by decide)).mp hf
      refine ⟨x, y - x, by omega, fun i hi => ?_⟩
      change x + i * (y - x) ∈ S
      interval_cases i
      · simpa using hx
      · simpa only [one_mul, show x + (y - x) = y by omega] using hy
      · simpa only [show x + 2 * (y - x) = z by omega] using hz
    have h3 : ThreeAPFree (S : Set ℕ) := by
      intro x hx y hy z hz he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hr
      · exact forbid hx hy hz hl he
      · exact forbid hz hy hx (by omega) (by omega)
    have H := h3.le_addRothNumber hs
    have hsets : Icc 1 N = Ico 1 (N + 1) := by ext x; simp
    rw [hsets, addRothNumber_Ico] at H
    simpa [hc] using H
  · obtain ⟨A, ha, hc, hf⟩ := rothNumberNat_spec N
    let S := A.map (addLeftEmbedding 1)
    have hs : S.card = rothNumberNat N := by simpa [S] using hc
    rw [← hs]
    apply card_le_r
    · rintro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      have hb := mem_range.mp (ha hy)
      change 1 + y ∈ Icc 1 N
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [apFree_iff (by decide : 1 < 3)]
      rintro ⟨x, d, hd, hap⟩
      have term (i : ℕ) (hi : i < 3) : ∃ b ∈ A, 1 + b = x + i * d := mem_map.mp (hap i hi)
      obtain ⟨b, hb, eb⟩ := term 0 (by decide)
      obtain ⟨c, hcc, ec⟩ := term 1 (by decide)
      obtain ⟨z, hz, ez⟩ := term 2 (by decide)
      simp only [zero_mul, one_mul, add_zero] at eb ec
      have he := hf hb hcc hz (by omega)
      omega

/-- Arbitrarily large failures of bounded square multiplicativity for the upstream three-term extremum. -/
theorem r_three_square_gain (C : ℝ) (hC : 0 < C) (K : ℕ) :
    ∃ j ≥ K, C * (r 3 (2 ^ j) : ℝ) ^ 2 < r 3 ((2 ^ j) ^ 2) := by
  let p (j : ℕ) : ℝ := (2 : ℝ) ^ j
  let v (j : ℕ) : ℝ := rothNumberNat (2 ^ j)
  let D (j : ℕ) : ℝ := Real.log (p j) - Real.log (v j)
  have hp (j : ℕ) : 0 < p j := by dsimp [p]; positivity
  have hb (j : ℕ) : p j * Real.exp (-4 * Real.sqrt (Real.log (p j))) ≤ v j := by
    simpa [p, v] using Behrend.roth_lower_bound (N := 2 ^ j)
  have hv (j : ℕ) : 0 < v j := (mul_pos (hp j) (Real.exp_pos _)).trans_le (hb j)
  have hD (j : ℕ) : D j ≤ 4 * Real.sqrt ((j : ℝ) * Real.log 2) := by
    have hl := Real.log_le_log (mul_pos (hp j) (Real.exp_pos _)) (hb j)
    rw [Real.log_mul (hp j).ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have he : Real.log (p j) = j * Real.log 2 := Real.log_pow _ _
    dsimp only [D]
    rw [he] at hl ⊢
    linarith
  have hun (B : ℝ) (M : ℕ) : ∃ j ≥ M, B < D j := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (rothNumberNat_isLittleO_id.def
      (Real.exp_pos (-(B + 1))))
    let j := max M N
    have hj : N ≤ 2 ^ j := (le_max_right M N).trans (Nat.lt_two_pow_self.le)
    have hle : v j ≤ Real.exp (-(B + 1)) * p j := by
      simpa [p, v, Real.norm_eq_abs] using hN _ hj
    have hl := Real.log_le_log (hv j) hle
    rw [Real.log_mul (Real.exp_pos _).ne' (hp j).ne', Real.log_exp] at hl
    exact ⟨j, le_max_left _ _, by dsimp [D]; linarith⟩
  have hsmall (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, D j ≤ ε * j := by
    obtain ⟨N, hN⟩ := exists_nat_ge (16 * Real.log 2 / ε ^ 2)
    refine ⟨N, fun j hj => (hD j).trans ?_⟩
    have hj0 : 0 ≤ (j : ℝ) := by positivity
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 := Real.sq_sqrt (mul_nonneg hj0 hlog)
    have hr : 16 * Real.log 2 ≤ (j : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos he)).mp (hN.trans (by exact_mod_cast hj))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_right hr hj0]
  obtain ⟨j, hj, h⟩ := square_defect_unbounded D hun hsmall (Real.log C) K
  have he : p (2 * j) = p j ^ 2 := by dsimp [p]; rw [Nat.mul_comm 2 j, pow_mul]
  dsimp only [D] at h
  rw [he, Real.log_pow] at h
  have hx : C * v j ^ 2 < v (2 * j) := by
    apply (Real.log_lt_log_iff (mul_pos hC (sq_pos_of_pos (hv j))) (hv _)).mp
    rw [Real.log_mul hC.ne' (sq_pos_of_pos (hv j)).ne', Real.log_pow]
    norm_num at h ⊢
    linarith [show Real.log (p j) = j * Real.log 2 from Real.log_pow _ _]
  refine ⟨j, hj, ?_⟩
  simp only [r_three_eq_roth]
  simpa only [v, Nat.mul_comm 2 j, pow_mul] using hx

/-- The reverse product bound fails uniformly on squares of comparable interval lengths. -/
theorem r_three_product_box (C : ℝ) (hC : 0 < C) (K : ℕ) :
    ∃ j ≥ K, ∀ a ∈ Icc (2 ^ j) (2 * 2 ^ j), ∀ b ∈ Icc (2 ^ j) (2 * 2 ^ j),
      C * (r 3 a : ℝ) * r 3 b < r 3 (a * b) := by
  obtain ⟨j, hj, hsq⟩ := r_three_square_gain (4 * C) (by positivity) K
  let n := (2 : ℕ) ^ j
  change 4 * C * (r 3 n : ℝ) ^ 2 < r 3 (n ^ 2) at hsq
  have hdouble : r 3 (2 * n) ≤ 2 * r 3 n := by
    simpa only [two_mul] using r_add_le (k := 3) (by decide) n n
  refine ⟨j, hj, ?_⟩
  intro a ha b hb
  change a ∈ Icc n (2 * n) at ha
  change b ∈ Icc n (2 * n) at hb
  have hbound (x : ℕ) (hx : x ≤ 2 * n) : (r 3 x : ℝ) ≤ 2 * r 3 n := by
    exact_mod_cast (r_mono (k := 3) (by decide) hx).trans hdouble
  have hprod := mul_le_mul (hbound a (mem_Icc.mp ha).2) (hbound b (mem_Icc.mp hb).2)
    (Nat.cast_nonneg (r 3 b)) (by positivity)
  have hab : n ^ 2 ≤ a * b := by
    simpa only [pow_two] using Nat.mul_le_mul (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have hlast : (r 3 (n ^ 2) : ℝ) ≤ r 3 (a * b) := by
    exact_mod_cast r_mono (k := 3) (by decide) hab
  calc
    C * (r 3 a : ℝ) * r 3 b = C * ((r 3 a : ℝ) * r 3 b) := by ring
    _ ≤ C * ((2 * r 3 n : ℝ) * (2 * r 3 n : ℝ)) := mul_le_mul_of_nonneg_left hprod hC.le
    _ = 4 * C * (r 3 n : ℝ) ^ 2 := by ring
    _ < r 3 (n ^ 2) := hsq
    _ ≤ r 3 (a * b) := hlast

/-- In particular the obstruction persists on consecutive, coprime factors. -/
theorem r_three_coprime_gain (C : ℝ) (hC : 0 < C) (K : ℕ) :
    ∃ n ≥ K, Nat.Coprime n (n + 1) ∧ C * (r 3 n : ℝ) * r 3 (n+1) < r 3 (n * (n+1)) := by
  obtain ⟨j, hj, hbox⟩ := r_three_product_box C hC K
  let n := (2 : ℕ) ^ j
  have hn : 0 < n := by dsimp [n]; positivity
  refine ⟨n, hj.trans Nat.lt_two_pow_self.le, by simp, ?_⟩
  exact hbox n (mem_Icc.mpr ⟨le_rfl, by change n ≤ 2*n; omega⟩)
    (n+1) (mem_Icc.mpr ⟨by change n ≤ n+1; omega, by change n+1 ≤ 2*n; omega⟩)

end Erdos142DyadicDensity
