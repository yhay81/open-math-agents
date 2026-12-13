import OMAStatements.S_mo_353644
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.P353644

open OMA.S_mo_353644

noncomputable def g (x : ℝ) : ℝ :=
  2 - Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * Real.sqrt 2 * x)

noncomputable def g' (x : ℝ) : ℝ :=
  -(2 * Real.pi * Real.cos (2 * Real.pi * x)) -
    2 * Real.pi * Real.sqrt 2 * Real.cos (2 * Real.pi * Real.sqrt 2 * x)

noncomputable def g'' (x : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) +
    8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * Real.sqrt 2 * x)

private lemma potential_eq (γ x : ℝ) : potential γ x = -(g x ^ γ) := rfl

private lemma g_zero : g 0 = 2 := by
  simp [g]

private lemma g_nonneg (x : ℝ) : 0 ≤ g x := by
  have h1 : Real.sin (2 * Real.pi * x) ≤ 1 := Real.sin_le_one _
  have h2 : Real.sin (2 * Real.pi * Real.sqrt 2 * x) ≤ 1 := Real.sin_le_one _
  unfold g
  linarith

private lemma g_pos (x : ℝ) (_hx : 0 < x) : 0 < g x := by
  by_contra h
  push Not at h
  have h0 : g x = 0 := le_antisymm h (g_nonneg x)
  have h1le : Real.sin (2 * Real.pi * x) ≤ 1 := Real.sin_le_one _
  have h2le : Real.sin (2 * Real.pi * Real.sqrt 2 * x) ≤ 1 := Real.sin_le_one _
  have h1 : Real.sin (2 * Real.pi * x) = 1 := by unfold g at h0; linarith
  have h2 : Real.sin (2 * Real.pi * Real.sqrt 2 * x) = 1 := by unfold g at h0; linarith
  rw [Real.sin_eq_one_iff] at h1 h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hx1 : x = (4 * (k : ℝ) + 1) / 4 := by
    have : 2 * Real.pi * x = 2 * Real.pi * ((4 * (k : ℝ) + 1) / 4) := by
      linarith [hk]
    exact mul_left_cancel₀ hpi this
  have hx2 : Real.sqrt 2 * x = (4 * (m : ℝ) + 1) / 4 := by
    have : 2 * Real.pi * (Real.sqrt 2 * x) = 2 * Real.pi * ((4 * (m : ℝ) + 1) / 4) := by
      linarith [hm]
    exact mul_left_cancel₀ hpi this
  have hne : (4 * k + 1 : ℤ) ≠ 0 := by omega
  have hneR : (4 * (k : ℝ) + 1) ≠ 0 := by exact_mod_cast hne
  have hq : (((4 * m + 1 : ℤ) / (4 * k + 1 : ℤ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    rw [div_eq_iff hneR]
    have hx' : 4 * x = 4 * (k : ℝ) + 1 := by linarith
    have hx2' : 4 * (Real.sqrt 2 * x) = 4 * (m : ℝ) + 1 := by linarith
    calc (4 * (m : ℝ) + 1) = 4 * (Real.sqrt 2 * x) := hx2'.symm
      _ = Real.sqrt 2 * (4 * x) := by ring
      _ = Real.sqrt 2 * (4 * (k : ℝ) + 1) := by rw [hx']
  exact irrational_sqrt_two ⟨((4 * m + 1 : ℤ) / (4 * k + 1 : ℤ) : ℚ), hq⟩

private lemma g_nat_ge_one (n : ℕ) : 1 ≤ g n := by
  unfold g
  have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
    rw [show (2 * Real.pi * (n : ℝ)) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  have h2 : Real.sin (2 * Real.pi * Real.sqrt 2 * (n : ℝ)) ≤ 1 := Real.sin_le_one _
  linarith

private lemma continuous_g : Continuous g := by
  unfold g; fun_prop

private lemma continuous_potential (γ : ℝ) (hγ : 0 < γ) : Continuous (potential γ) := by
  have : potential γ = fun x => -(g x ^ γ) := rfl
  rw [this]
  exact (continuous_g.rpow_const fun _ => Or.inr hγ.le).neg

private lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (g' x) x := by
  have h1 : HasDerivAt (fun t => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul (2 * Real.pi)).sin)
  have h2 : HasDerivAt (fun t => Real.sin (2 * Real.pi * Real.sqrt 2 * t))
      (Real.cos (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul (2 * Real.pi * Real.sqrt 2)).sin)
  have h3 := ((hasDerivAt_const x (2 : ℝ)).sub h1).sub h2
  have hfg : (((fun _ : ℝ => (2 : ℝ)) - fun t => Real.sin (2 * Real.pi * t)) -
      fun t => Real.sin (2 * Real.pi * Real.sqrt 2 * t)) = g := rfl
  have hd : (0 - Real.cos (2 * Real.pi * x) * (2 * Real.pi)) -
      Real.cos (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2) = g' x := by
    unfold g'; ring
  rw [← hfg, ← hd]
  exact h3

private lemma hasDerivAt_g' (x : ℝ) : HasDerivAt g' (g'' x) x := by
  have h1 : HasDerivAt (fun t => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul (2 * Real.pi)).cos)
  have h2 : HasDerivAt (fun t => Real.cos (2 * Real.pi * Real.sqrt 2 * t))
      (-Real.sin (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul (2 * Real.pi * Real.sqrt 2)).cos)
  have h3 := (h1.const_mul (-(2 * Real.pi))).sub (h2.const_mul (2 * Real.pi * Real.sqrt 2))
  have hfg : ((fun y : ℝ => -(2 * Real.pi) * Real.cos (2 * Real.pi * y)) -
      fun y : ℝ => 2 * Real.pi * Real.sqrt 2 * Real.cos (2 * Real.pi * Real.sqrt 2 * y)) = g' := by
    funext t; unfold g'; simp only [Pi.sub_apply]; ring
  have hd : -(2 * Real.pi) * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) -
      2 * Real.pi * Real.sqrt 2 * (-Real.sin (2 * Real.pi * Real.sqrt 2 * x) *
        (2 * Real.pi * Real.sqrt 2)) = g'' x := by
    unfold g''
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    ring
  rw [← hfg, ← hd]
  exact h3

private lemma hasDerivAt_potential {γ x : ℝ} (hx : 0 < x) :
    HasDerivAt (potential γ) (-(γ * g x ^ (γ - 1) * g' x)) x := by
  have hgp : g x ≠ 0 := (g_pos x hx).ne'
  have hr : HasDerivAt (fun t => g t ^ γ) (γ * g x ^ (γ - 1) * g' x) x := by
    have h1 := (hasDerivAt_g x).rpow_const (p := γ) (Or.inl hgp)
    rw [show γ * g x ^ (γ - 1) * g' x = g' x * γ * g x ^ (γ - 1) by ring]
    exact h1
  exact hr.neg

private lemma g''_pos_of_g_lt_half {x : ℝ} (hx : g x < 1 / 2) : 0 < g'' x := by
  have h1le : Real.sin (2 * Real.pi * x) ≤ 1 := Real.sin_le_one _
  have h2le : Real.sin (2 * Real.pi * Real.sqrt 2 * x) ≤ 1 := Real.sin_le_one _
  unfold g at hx
  have h1 : 1 / 2 < Real.sin (2 * Real.pi * x) := by linarith
  have h2 : 1 / 2 < Real.sin (2 * Real.pi * Real.sqrt 2 * x) := by linarith
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  unfold g''
  nlinarith

private lemma abs_g''_le (x : ℝ) : |g'' x| ≤ 12 * Real.pi ^ 2 := by
  unfold g''
  have h1 : |Real.sin (2 * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (2 * Real.pi * Real.sqrt 2 * x)| ≤ 1 := Real.abs_sin_le_one _
  have hpi2 : 0 ≤ Real.pi ^ 2 := by positivity
  calc |4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) +
        8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * Real.sqrt 2 * x)|
      ≤ |4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x)| +
        |8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * Real.sqrt 2 * x)| := abs_add_le _ _
    _ = 4 * Real.pi ^ 2 * |Real.sin (2 * Real.pi * x)| +
        8 * Real.pi ^ 2 * |Real.sin (2 * Real.pi * Real.sqrt 2 * x)| := by
          simp only [abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Real.pi ^ 2)]
    _ ≤ 4 * Real.pi ^ 2 * 1 + 8 * Real.pi ^ 2 * 1 := by nlinarith
    _ = 12 * Real.pi ^ 2 := by ring

private lemma exists_g_lt {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, 0 < x ∧ g x < ε := by
  let δ : ℝ := min (1 / 2) (ε / (2 * Real.pi))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hdense : Dense (AddSubgroup.closure ({Real.sqrt 2, (1 : ℝ)} : Set ℝ) : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    simpa using irrational_sqrt_two
  obtain ⟨u, hu_mem, hu_Ioo⟩ := hdense.exists_mem_open (isOpen_Ioo (a := (0 : ℝ)) (b := δ))
    ⟨δ / 2, by linarith, by linarith⟩
  have hu_pos : 0 < u := hu_Ioo.1
  have hu_lt : u < δ := hu_Ioo.2
  -- Express u = p * √2 + q for integers p, q
  have hpair : ∀ y ∈ AddSubgroup.closure ({Real.sqrt 2, (1 : ℝ)} : Set ℝ),
      ∃ p q : ℤ, (p : ℝ) * Real.sqrt 2 + (q : ℝ) = y := by
    intro y hy
    refine AddSubgroup.closure_induction
      (p := fun y _ => ∃ p q : ℤ, (p : ℝ) * Real.sqrt 2 + (q : ℝ) = y)
      (fun x hx => ?_) ⟨0, 0, by simp⟩
      (fun x y _ _ ⟨p1, q1, h1⟩ ⟨p2, q2, h2⟩ => ⟨p1 + p2, q1 + q2, by push_cast; linarith⟩)
      (fun x _ ⟨p1, q1, h1⟩ => ⟨-p1, -q1, by push_cast; linarith⟩) hy
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  obtain ⟨p, q, hpq⟩ := hpair u hu_mem
  have hp_ne : p ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hpq
    have hq1 : (0 : ℝ) < (q : ℝ) := hpq ▸ hu_pos
    have hq2 : (q : ℝ) < 1 := lt_of_lt_of_le (hpq ▸ hu_lt) (by linarith)
    have hq1' : (0 : ℤ) < q := by exact_mod_cast hq1
    have hq2' : q < 1 := by exact_mod_cast hq2
    omega
  let t : ℝ := 1 / 4 - Real.sqrt 2 / 4
  have hkn : ∃ (k : ℕ) (m : ℤ), |(k : ℝ) * Real.sqrt 2 - (m : ℝ) - t| < δ := by
    rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
    · -- p < 0, so -p > 0
      let p' : ℕ := (-p).toNat
      have hp'_pos : 0 < p' := by omega
      have hp'_cast : (p' : ℝ) = -(p : ℝ) := by
        have : (p' : ℤ) = -p := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      let j : ℕ := ⌊(1 - Int.fract t) / u⌋₊ + 1
      have hj_pos : 0 < j := Nat.succ_pos _
      have hju1 : 1 - Int.fract t < (j : ℝ) * u := by
        have h1 : (1 - Int.fract t) / u < (j : ℝ) := by
          dsimp [j]; push_cast; exact Nat.lt_floor_add_one _
        exact (div_lt_iff₀ hu_pos).1 h1
      have hju2 : (j : ℝ) * u ≤ 1 - Int.fract t + u := by
        have h1 : (⌊(1 - Int.fract t) / u⌋₊ : ℝ) ≤ (1 - Int.fract t) / u :=
          Nat.floor_le (div_nonneg (by linarith [Int.fract_lt_one t]) hu_pos.le)
        have h2 : ((j : ℝ) - 1) ≤ (1 - Int.fract t) / u := by
          dsimp [j]; push_cast; linarith
        have h3 := (le_div_iff₀ hu_pos).1 h2
        linarith
      refine ⟨j * p', (j : ℤ) * q - ⌊t⌋ - 1, ?_⟩
      have hval : ((j * p' : ℕ) : ℝ) * Real.sqrt 2 - (((j : ℤ) * q - ⌊t⌋ - 1 : ℤ) : ℝ) - t =
          (1 - Int.fract t) - (j : ℝ) * u := by
        push_cast
        rw [hp'_cast, ← hpq, Int.fract]
        ring
      rw [hval, abs_lt]
      constructor <;> linarith
    · -- p > 0
      let p' : ℕ := p.toNat
      have hp'_cast : (p' : ℝ) = (p : ℝ) := by
        have : (p' : ℤ) = p := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      let j : ℕ := ⌊Int.fract t / u⌋₊ + 1
      have hju1 : Int.fract t < (j : ℝ) * u := by
        have h1 : Int.fract t / u < (j : ℝ) := by
          dsimp [j]; push_cast; exact Nat.lt_floor_add_one _
        exact (div_lt_iff₀ hu_pos).1 h1
      have hju2 : (j : ℝ) * u ≤ Int.fract t + u := by
        have h1 : (⌊Int.fract t / u⌋₊ : ℝ) ≤ Int.fract t / u :=
          Nat.floor_le (div_nonneg (Int.fract_nonneg t) hu_pos.le)
        have h2 : ((j : ℝ) - 1) ≤ Int.fract t / u := by
          dsimp [j]; push_cast; linarith
        have h3 := (le_div_iff₀ hu_pos).1 h2
        linarith
      refine ⟨j * p', -(j : ℤ) * q - ⌊t⌋, ?_⟩
      have hval : ((j * p' : ℕ) : ℝ) * Real.sqrt 2 - ((-(j : ℤ) * q - ⌊t⌋ : ℤ) : ℝ) - t =
          (j : ℝ) * u - Int.fract t := by
        push_cast
        rw [hp'_cast, ← hpq, Int.fract]
        ring
      rw [hval, abs_lt]
      constructor <;> linarith
  obtain ⟨k, m, hkm⟩ := hkn
  refine ⟨(k : ℝ) + 1 / 4, by positivity, ?_⟩
  unfold g
  have hsin1 : Real.sin (2 * Real.pi * ((k : ℝ) + 1 / 4)) = 1 := by
    rw [show 2 * Real.pi * ((k : ℝ) + 1 / 4) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin2_ref : Real.sin (2 * Real.pi * ((m : ℝ) + 1 / 4)) = 1 := by
    rw [show 2 * Real.pi * ((m : ℝ) + 1 / 4) = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hdiff : |Real.sin (2 * Real.pi * ((m : ℝ) + 1 / 4)) -
      Real.sin (2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4))| ≤
      |2 * Real.pi * ((m : ℝ) + 1 / 4) - 2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4)| :=
    Real.abs_sin_sub_sin_le _ _
  have harg : |2 * Real.pi * ((m : ℝ) + 1 / 4) - 2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4)| =
      (2 * Real.pi) * |(k : ℝ) * Real.sqrt 2 - (m : ℝ) - t| := by
    have : 2 * Real.pi * ((m : ℝ) + 1 / 4) - 2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4) =
        -(2 * Real.pi) * ((k : ℝ) * Real.sqrt 2 - (m : ℝ) - t) := by
      dsimp [t]; ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have hbound : 1 - Real.sin (2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4)) < ε := by
    have h1 : 1 - Real.sin (2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4)) ≤
        (2 * Real.pi) * |(k : ℝ) * Real.sqrt 2 - (m : ℝ) - t| := by
      have heq1 : 1 - Real.sin (2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4)) =
          Real.sin (2 * Real.pi * ((m : ℝ) + 1 / 4)) -
            Real.sin (2 * Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 4)) := by
        rw [hsin2_ref]
      rw [heq1, ← harg]
      exact (le_abs_self _).trans hdiff
    have h2 : (2 * Real.pi) * |(k : ℝ) * Real.sqrt 2 - (m : ℝ) - t| < (2 * Real.pi) * δ :=
      mul_lt_mul_of_pos_left hkm (by positivity)
    have h3 : (2 * Real.pi) * δ ≤ ε := by
      have : δ ≤ ε / (2 * Real.pi) := min_le_right _ _
      exact (le_div_iff₀' (by positivity)).1 this
    linarith
  linarith

/-- Quadratic upper bound on `r - potential γ x` near a critical point `a` with `g' a = 0`. -/
private lemma sub_potential_le_sq {γ a x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hg'a : g' a = 0) (hxle : x ≤ a) (hga_le : g a ≤ g x) :
    potential γ a - potential γ x ≤
      (γ * g a ^ (γ - 1) * (12 * Real.pi ^ 2)) * (a - x) ^ 2 := by
  -- Step 1: |g' t| ≤ 12 π² (a - t) for t ∈ [x, a]
  have hg'_bound : ∀ t ∈ Icc x a, |g' t| ≤ 12 * Real.pi ^ 2 * (a - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hta
    · simp [hg'a]
    · have hmvt := exists_hasDerivAt_eq_slope g' g'' hta
        (fun s _ => (hasDerivAt_g' s).continuousAt.continuousWithinAt)
        (fun s _ => hasDerivAt_g' s)
      obtain ⟨c, _, hc⟩ := hmvt
      have hdiff : g' a - g' t = g'' c * (a - t) := by
        have hne : a - t ≠ 0 := by linarith
        exact ((eq_div_iff hne).1 hc).symm
      have hgt : g' t = -(g'' c * (a - t)) := by linarith [hg'a]
      rw [hgt, abs_neg, abs_mul, abs_of_pos (sub_pos.2 hta)]
      exact mul_le_mul_of_nonneg_right (abs_g''_le c) (sub_nonneg.2 hta.le)
  -- Step 2: g x - g a ≤ 12 π² (a - x)²
  have hg_diff : g x - g a ≤ 12 * Real.pi ^ 2 * (a - x) ^ 2 := by
    rcases eq_or_lt_of_le hxle with rfl | hxa
    · simp
    · have hmvt := exists_hasDerivAt_eq_slope g g' hxa
        (fun s _ => (hasDerivAt_g s).continuousAt.continuousWithinAt)
        (fun s _ => hasDerivAt_g s)
      obtain ⟨c, hcIoo, hc⟩ := hmvt
      have hdiff : g a - g x = g' c * (a - x) := by
        have hne : a - x ≠ 0 := by linarith
        exact ((eq_div_iff hne).1 hc).symm
      have h1 : g x - g a ≤ |g' c| * (a - x) := by
        have : g x - g a = (-g' c) * (a - x) := by linarith
        rw [this]
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) (by linarith)
      have h2 : |g' c| ≤ 12 * Real.pi ^ 2 * (a - c) := hg'_bound c ⟨hcIoo.1.le, hcIoo.2.le⟩
      have h3 : a - c ≤ a - x := by linarith [hcIoo.1]
      have hpi2 : 0 ≤ 12 * Real.pi ^ 2 := by positivity
      calc g x - g a
          ≤ |g' c| * (a - x) := h1
        _ ≤ (12 * Real.pi ^ 2 * (a - c)) * (a - x) :=
            mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hxa.le)
        _ ≤ (12 * Real.pi ^ 2 * (a - x)) * (a - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hpi2) (sub_nonneg.2 hxa.le)
        _ = 12 * Real.pi ^ 2 * (a - x) ^ 2 := by ring
  -- Step 3: (g x)^γ - (g a)^γ ≤ γ * (g a)^(γ - 1) * (g x - g a)
  have hrpow : g x ^ γ - g a ^ γ ≤ γ * g a ^ (γ - 1) * (g x - g a) := by
    rcases eq_or_lt_of_le hga_le with hEq | hlt
    · simp [hEq]
    · have hga_pos : 0 < g a := g_pos a ha
      have hmvt := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ γ)
        (fun u : ℝ => γ * u ^ (γ - 1)) hlt
        (fun u hu => (Real.hasDerivAt_rpow_const (p := γ)
          (Or.inl (lt_of_lt_of_le hga_pos hu.1).ne')).continuousAt.continuousWithinAt)
        (fun u hu => Real.hasDerivAt_rpow_const (p := γ)
          (Or.inl (lt_trans hga_pos hu.1).ne'))
      obtain ⟨c, hcIoo, hc⟩ := hmvt
      have hdiff : g x ^ γ - g a ^ γ = γ * c ^ (γ - 1) * (g x - g a) := by
        have hne : g x - g a ≠ 0 := by linarith
        exact ((eq_div_iff hne).1 hc).symm
      rw [hdiff]
      have hcp : c ^ (γ - 1) ≤ g a ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hga_pos hcIoo.1.le (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp hγ0.le) (sub_nonneg.2 hlt.le)
  have hpot : potential γ a - potential γ x = g x ^ γ - g a ^ γ := by
    simp only [potential_eq]; ring
  rw [hpot]
  have hcoeff : 0 ≤ γ * g a ^ (γ - 1) := mul_nonneg hγ0.le (Real.rpow_nonneg (g_pos a ha).le _)
  calc g x ^ γ - g a ^ γ
      ≤ γ * g a ^ (γ - 1) * (g x - g a) := hrpow
    _ ≤ γ * g a ^ (γ - 1) * (12 * Real.pi ^ 2 * (a - x) ^ 2) :=
        mul_le_mul_of_nonneg_left hg_diff hcoeff
    _ = (γ * g a ^ (γ - 1) * (12 * Real.pi ^ 2)) * (a - x) ^ 2 := by ring

/-- Record-breaking local maximum `a > 0` with `g a < 1/2` and `potential γ a > max (potential γ 0) (-δ)`. -/
private lemma exists_record_max {γ δ : ℝ} (hγ0 : 0 < γ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ g a < 1 / 2 ∧
      potential γ 0 < potential γ a ∧ -δ < potential γ a ∧ potential γ a < 0 ∧
      firstTurningPoint γ (potential γ a) a ∧ deriv (potential γ) a = 0 ∧ g' a = 0 := by
  let δ₁ : ℝ := min δ ((1 / 2 : ℝ) ^ γ)
  have hδ₁pos : 0 < δ₁ := lt_min hδ (Real.rpow_pos_of_pos (by norm_num) _)
  let ε : ℝ := δ₁ ^ (1 / γ)
  have hεpos : 0 < ε := Real.rpow_pos_of_pos hδ₁pos _
  obtain ⟨x₁, hx₁pos, hgx₁⟩ := exists_g_lt hεpos
  have hgx₁_pow : g x₁ ^ γ < δ₁ := by
    have h1 : g x₁ ^ γ < ε ^ γ := Real.rpow_lt_rpow (g_pos x₁ hx₁pos).le hgx₁ hγ0
    have h2 : ε ^ γ = δ₁ := by
      dsimp [ε]
      rw [← Real.rpow_mul hδ₁pos.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
    linarith
  have hpot_x₁_gt : -δ₁ < potential γ x₁ := by
    rw [potential_eq]; linarith
  have hpot_x₁_gt_neg_one : -1 < potential γ x₁ := by
    have hhalf : (1 / 2 : ℝ) ^ γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ0
    have : δ₁ < 1 := lt_of_le_of_lt (min_le_right _ _) hhalf
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt x₁
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans hx₁pos hN
  have hpot_N : potential γ (N : ℝ) ≤ -1 := by
    rw [potential_eq]
    have h1 : (1 : ℝ) ≤ g (N : ℝ) ^ γ := Real.one_le_rpow (g_nat_ge_one N) hγ0.le
    linarith
  have hpot_0 : potential γ 0 ≤ -1 := by
    rw [potential_eq, g_zero]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ0.le
    linarith
  -- Maximum of potential γ on [0, N]
  have hcomp : IsCompact (Icc (0 : ℝ) N) := isCompact_Icc
  have hne : (Icc (0 : ℝ) N).Nonempty := ⟨0, le_rfl, hNpos.le⟩
  obtain ⟨xm, hxm_mem, hxm_max⟩ := hcomp.exists_isMaxOn hne (continuous_potential γ hγ0).continuousOn
  let r : ℝ := potential γ xm
  have hr_ge_x₁ : potential γ x₁ ≤ r := hxm_max ⟨hx₁pos.le, hN.le⟩
  have hr_gt_neg_δ₁ : -δ₁ < r := lt_of_lt_of_le hpot_x₁_gt hr_ge_x₁
  have hr_gt_neg_δ : -δ < r := by linarith [min_le_left δ ((1 / 2 : ℝ) ^ γ)]
  have hr_gt_neg_one : -1 < r := lt_of_lt_of_le hpot_x₁_gt_neg_one hr_ge_x₁
  have hr_gt_0 : potential γ 0 < r := lt_of_le_of_lt hpot_0 hr_gt_neg_one
  have hr_gt_N : potential γ (N : ℝ) < r := lt_of_le_of_lt hpot_N hr_gt_neg_one
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) N | potential γ x = r}
  have hS_ne : S.Nonempty := ⟨xm, hxm_mem, rfl⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (continuous_potential γ hγ0) continuous_const)
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  let a : ℝ := sInf S
  have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_pot : potential γ a = r := ha_mem.2
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha_mem.1.1 with h0 | hpos
    · have : potential γ 0 = r := by rw [h0, ha_pot]
      linarith
    · exact hpos
  have ha_lt_N : a < N := by
    rcases eq_or_lt_of_le ha_mem.1.2 with hEq | hlt
    · have : potential γ (N : ℝ) = r := by rw [← hEq, ha_pot]
      linarith
    · exact hlt
  have hga_lt_half : g a < 1 / 2 := by
    have h1 : g a ^ γ < (1 / 2 : ℝ) ^ γ := by
      have : -((1 / 2 : ℝ) ^ γ) < potential γ a := by
        rw [ha_pot]; linarith [min_le_right δ ((1 / 2 : ℝ) ^ γ)]
      rw [potential_eq] at this; linarith
    by_contra hge
    push Not at hge
    have : (1 / 2 : ℝ) ^ γ ≤ g a ^ γ := Real.rpow_le_rpow (by norm_num) hge hγ0.le
    linarith
  have hr_lt_zero : potential γ a < 0 := by
    rw [potential_eq]
    have := Real.rpow_pos_of_pos (g_pos a ha_pos) γ
    linarith
  have hftp : firstTurningPoint γ (potential γ a) a := by
    refine ⟨⟨ha_pos, rfl⟩, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have hxS : x ∈ S := ⟨⟨hx.1.le, (hlt.trans ha_lt_N).le⟩, hx.2.trans ha_pot⟩
    exact not_le_of_gt hlt (csInf_le hS_bdd hxS)
  have hlocmax : IsLocalMax (potential γ) a := by
    filter_upwards [Ioo_mem_nhds ha_pos ha_lt_N] with x hx
    rw [ha_pot]
    exact hxm_max ⟨hx.1.le, hx.2.le⟩
  have hderiv : deriv (potential γ) a = 0 := hlocmax.deriv_eq_zero
  have hg'a : g' a = 0 := by
    have hd := (hasDerivAt_potential (γ := γ) ha_pos).deriv
    rw [hderiv] at hd
    have hne : γ * g a ^ (γ - 1) ≠ 0 :=
      mul_ne_zero hγ0.ne' (Real.rpow_pos_of_pos (g_pos a ha_pos) _).ne'
    have : γ * g a ^ (γ - 1) * g' a = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  exact ⟨a, ha_pos, hga_lt_half, ha_pot ▸ hr_gt_0, ha_pot ▸ hr_gt_neg_δ,
    hr_lt_zero, hftp, hderiv, hg'a⟩

private lemma not_integrableOn_inv_sub {a η : ℝ} (hη : 0 < η) :
    ¬ IntegrableOn (fun x : ℝ => (a - x)⁻¹) (Ioo (a - η) a) := by
  intro hint
  have hii : IntervalIntegrable (fun x : ℝ => (a - x)⁻¹) volume (a - η) a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact hint
  have hcomp : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 η := by
    have h1 := hii.comp_sub_left a
    simpa [sub_sub_cancel, sub_self] using h1.symm
  rw [intervalIntegrable_inv_iff] at hcomp
  rcases hcomp with h0 | hnotmem
  · linarith
  · exact hnotmem Set.left_mem_uIcc

end OMA.P353644

open OMA.P353644 OMA.S_mo_353644 in
theorem OMA.solution : type_of% @OMA.S_mo_353644.main := by
  intro γ hγ0 hγ1
  constructor
  · -- Part 1: Divergent singular first turning points
    intro δ hδ
    obtain ⟨a, ha_pos, hga_half, hpot0, hpotδ, hpot_neg, hftp, hderiv, hg'a⟩ :=
      exists_record_max (γ := γ) (δ := δ) hγ0 hδ
    refine ⟨potential γ a, a, hpot0, hpotδ, hpot_neg, hftp, hderiv, ?_⟩
    intro hint
    -- On (0, a), potential γ x < potential γ a, so g a < g x
    have hlt_on : ∀ x ∈ Ioo 0 a, potential γ x < potential γ a := by
      intro x hx
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hEq | hgt
      · exact not_le_of_gt hx.2 (hftp.2 ⟨hx.1, hEq.symm⟩)
      · -- IVT on [0, x] gives y ∈ (0, x) with potential γ y = potential γ a
        have hivt := intermediate_value_Icc hx.1.le (continuous_potential γ hγ0).continuousOn
        obtain ⟨y, hy, hyEq⟩ := hivt ⟨hpot0.le, hgt.le⟩
        have hypos : 0 < y := by
          rcases eq_or_lt_of_le hy.1 with rfl | hp
          · linarith
          · exact hp
        exact not_le_of_gt (lt_of_le_of_lt hy.2 hx.2) (hftp.2 ⟨hypos, hyEq⟩)
    let C₀ : ℝ := γ * g a ^ (γ - 1) * (12 * Real.pi ^ 2)
    have hC₀ : 0 < C₀ := by
      have := Real.rpow_pos_of_pos (g_pos a ha_pos) (γ - 1)
      positivity
    let c : ℝ := 1 / Real.sqrt (2 * C₀)
    have hc : 0 < c := by positivity
    have hbound : ∀ x ∈ Ioo 0 a, c * (a - x)⁻¹ ≤ timeIntegrand γ (potential γ a) x := by
      intro x hx
      have hga_le : g a ≤ g x := by
        have h1 : g a ^ γ < g x ^ γ := by
          have := hlt_on x hx
          simp only [potential_eq] at this; linarith
        by_contra hlt; push Not at hlt
        have := Real.rpow_le_rpow (g_pos x hx.1).le hlt.le hγ0.le
        linarith
      have hdiff_pos : 0 < potential γ a - potential γ x := by linarith [hlt_on x hx]
      have hdiff_le : potential γ a - potential γ x ≤ C₀ * (a - x) ^ 2 :=
        sub_potential_le_sq hγ0 hγ1 ha_pos hg'a hx.2.le hga_le
      have hsqrt_le : Real.sqrt (2 * (potential γ a - potential γ x)) ≤
          Real.sqrt (2 * C₀) * (a - x) := by
        calc Real.sqrt (2 * (potential γ a - potential γ x))
            ≤ Real.sqrt (2 * C₀ * (a - x) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt (2 * C₀) * Real.sqrt ((a - x) ^ 2) :=
              Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 * C₀) * (a - x) := by
              rw [Real.sqrt_sq (by linarith [hx.2])]
      have hsqrt_pos : 0 < Real.sqrt (2 * (potential γ a - potential γ x)) :=
        Real.sqrt_pos.2 (by linarith)
      unfold timeIntegrand
      calc c * (a - x)⁻¹
          = 1 / (Real.sqrt (2 * C₀) * (a - x)) := by dsimp [c]; field_simp
        _ ≤ 1 / Real.sqrt (2 * (potential γ a - potential γ x)) :=
            one_div_le_one_div_of_le hsqrt_pos hsqrt_le
    have hmeas : AEStronglyMeasurable (fun x : ℝ => c * (a - x)⁻¹)
        (volume.restrict (Ioo 0 a)) := by
      have hcont : ContinuousOn (fun x : ℝ => c * (a - x)⁻¹) (Ioo 0 a) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
          fun x hx => sub_ne_zero.2 hx.2.ne')
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hint_c : IntegrableOn (fun x : ℝ => c * (a - x)⁻¹) (Ioo 0 a) := by
      refine hint.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.2 (by linarith [hx.2])))]
      exact hbound x hx
    have hint_inv : IntegrableOn (fun x : ℝ => (a - x)⁻¹) (Ioo (a - a) a) := by
      rw [sub_self]
      have h1 : Integrable (fun x : ℝ => c⁻¹ * (c * (a - x)⁻¹)) (volume.restrict (Ioo 0 a)) :=
        hint_c.const_mul c⁻¹
      have h2 : (fun x : ℝ => c⁻¹ * (c * (a - x)⁻¹)) = fun x : ℝ => (a - x)⁻¹ := by
        funext x; exact inv_mul_cancel_left₀ hc.ne' _
      rwa [h2] at h1
    exact not_integrableOn_inv_sub ha_pos hint_inv
  · -- Part 2: Regular first turning points with arbitrarily large |r|^p * ∫ timeIntegrand
    intro δ p M hδ hp hM
    obtain ⟨a, ha_pos, hga_half, hpot0, hpotδ, hpot_neg, hftp, hderiv, hg'a⟩ :=
      exists_record_max (γ := γ) (δ := δ) hγ0 hδ
    have hlt_on : ∀ x ∈ Ioo 0 a, potential γ x < potential γ a := by
      intro x hx
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hEq | hgt
      · exact not_le_of_gt hx.2 (hftp.2 ⟨hx.1, hEq.symm⟩)
      · have hivt := intermediate_value_Icc hx.1.le (continuous_potential γ hγ0).continuousOn
        obtain ⟨y, hy, hyEq⟩ := hivt ⟨hpot0.le, hgt.le⟩
        have hypos : 0 < y := by
          rcases eq_or_lt_of_le hy.1 with rfl | hp'
          · linarith
          · exact hp'
        exact not_le_of_gt (lt_of_le_of_lt hy.2 hx.2) (hftp.2 ⟨hypos, hyEq⟩)
    -- Choose η ∈ (0, a) such that g < 1/2 on [a - η, a]
    have hnhds : ∀ᶠ x in 𝓝 a, g x < 1 / 2 :=
      continuous_g.continuousAt.eventually (Iio_mem_nhds hga_half)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ρ, hρpos, hρ⟩ := hnhds
    let η : ℝ := min (a / 2) (ρ / 2)
    have hηpos : 0 < η := lt_min (by linarith) (by linarith)
    have hηlt : η < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hg_lt_half_on : ∀ x ∈ Icc (a - η) a, g x < 1 / 2 := by
      intro x hx
      apply hρ
      rw [Real.dist_eq, abs_lt]
      have : η ≤ ρ / 2 := min_le_right _ _
      constructor <;> linarith [hx.1, hx.2]
    -- On [a - η, a], g'' > 0, so g' is strictly increasing, hence g' < 0 on [a - η, a)
    have hg'_strictMono : StrictMonoOn g' (Icc (a - η) a) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun x _ => (hasDerivAt_g' x).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_g' x).deriv]
        exact g''_pos_of_g_lt_half (hg_lt_half_on x ⟨hx.1.le, hx.2.le⟩)
    have hg'_neg : ∀ x ∈ Ico (a - η) a, g' x < 0 := by
      intro x hx
      rw [← hg'a]
      exact hg'_strictMono ⟨hx.1, hx.2.le⟩ ⟨by linarith, le_rfl⟩ hx.2
    have hpot_deriv_pos : ∀ x ∈ Ico (a - η) a, 0 < deriv (potential γ) x := by
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_potential (γ := γ) hxpos).deriv]
      have h1 : 0 < γ * g x ^ (γ - 1) :=
        mul_pos hγ0 (Real.rpow_pos_of_pos (g_pos x hxpos) _)
      have h2 := hg'_neg x hx
      nlinarith
    have hpot_strictMono : StrictMonoOn (potential γ) (Icc (a - η) a) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact (continuous_potential γ hγ0).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact hpot_deriv_pos x ⟨hx.1.le, hx.2⟩
    -- Maximum of potential γ on [0, a - η] is strictly less than potential γ a
    have hcomp_left : IsCompact (Icc (0 : ℝ) (a - η)) := isCompact_Icc
    obtain ⟨xl, hxl_mem, hxl_max⟩ :=
      hcomp_left.exists_isMaxOn ⟨0, le_rfl, by linarith⟩ (continuous_potential γ hγ0).continuousOn
    have hm_lt : potential γ xl < potential γ a := by
      rcases eq_or_lt_of_le hxl_mem.1 with h0 | hpos
      · rw [← h0]; exact hpot0
      · exact hlt_on xl ⟨hpos, lt_of_le_of_lt hxl_mem.2 (by linarith)⟩
    -- Quadratic bound constant from Part 1
    let C₀ : ℝ := γ * g a ^ (γ - 1) * (12 * Real.pi ^ 2)
    have hC₀ : 0 < C₀ := by
      have := Real.rpow_pos_of_pos (g_pos a ha_pos) (γ - 1)
      positivity
    let c : ℝ := 1 / Real.sqrt (2 * C₀)
    have hc : 0 < c := by positivity
    -- Threshold for |r|^p * c * log(η / (a - b)) > M
    have hpot_abs_pos : 0 < |potential γ a| ^ p :=
      Real.rpow_pos_of_pos (abs_pos.2 hpot_neg.ne) p
    -- Choose η₁ ∈ (0, η) such that for b ∈ (a - η₁, a), potential γ b > max (potential γ xl) (max (potential γ 0) (-δ))
    let thresh : ℝ := max (potential γ xl) (max (potential γ 0) (-δ))
    have hthresh_lt : thresh < potential γ a :=
      max_lt hm_lt (max_lt hpot0 hpotδ)
    have hcont_a : ∀ᶠ x in 𝓝 a, thresh < potential γ x :=
      (continuous_potential γ hγ0).continuousAt.eventually (Ioi_mem_nhds hthresh_lt)
    rw [Metric.eventually_nhds_iff] at hcont_a
    obtain ⟨ρ₁, hρ₁pos, hρ₁⟩ := hcont_a
    let target : ℝ := M / (|potential γ a| ^ p * c) + 1
    let gap : ℝ := min (min (η / 2) (ρ₁ / 2)) (η * Real.exp (-target))
    have hgap_pos : 0 < gap :=
      lt_min (lt_min (by linarith) (by linarith)) (mul_pos hηpos (Real.exp_pos _))
    let b : ℝ := a - gap
    have hb_gt : a - η < b := by
      have : gap ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [b]; linarith
    have hb_lt : b < a := by dsimp [b]; linarith
    have hb_pos : 0 < b := by linarith
    have hpot_b_gt_thresh : thresh < potential γ b := by
      apply hρ₁
      rw [Real.dist_eq, abs_lt]
      have : gap ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [b]; constructor <;> linarith
    have hpot_b_gt_xl : potential γ xl < potential γ b :=
      lt_of_le_of_lt (le_max_left _ _) hpot_b_gt_thresh
    have hpot_b_gt_0 : potential γ 0 < potential γ b :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hpot_b_gt_thresh
    have hpot_b_gt_δ : -δ < potential γ b :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hpot_b_gt_thresh
    have hpot_b_lt_a : potential γ b < potential γ a := hlt_on b ⟨hb_pos, hb_lt⟩
    have hpot_b_neg : potential γ b < 0 := lt_trans hpot_b_lt_a hpot_neg
    -- First turning point at b
    have hftp_b : firstTurningPoint γ (potential γ b) b := by
      refine ⟨⟨hb_pos, rfl⟩, fun x hx => ?_⟩
      by_contra hlt
      push Not at hlt
      by_cases hle : x ≤ a - η
      · have : potential γ x ≤ potential γ xl := hxl_max ⟨hx.1.le, hle⟩
        linarith [hx.2]
      · push Not at hle
        have : potential γ x < potential γ b :=
          hpot_strictMono ⟨hle.le, (hlt.trans hb_lt).le⟩ ⟨hb_gt.le, hb_lt.le⟩ hlt
        linarith [hx.2]
    have hderiv_b : 0 < deriv (potential γ) b := hpot_deriv_pos b ⟨hb_gt.le, hb_lt⟩
    -- Integrability of timeIntegrand γ (potential γ b) on Ioo 0 b
    have hint_b : IntegrableOn (timeIntegrand γ (potential γ b)) (Ioo 0 b) := by
      -- Near b, (potential γ b - potential γ x) / (b - x) → deriv (potential γ) b > 0
      have hhd : HasDerivAt (potential γ) (deriv (potential γ) b) b := by
        rw [(hasDerivAt_potential (γ := γ) hb_pos).deriv]
        exact hasDerivAt_potential hb_pos
      have hslope := hhd.tendsto_slope_zero_left
      have hev := hslope.eventually (Ioi_mem_nhds (half_lt_self hderiv_b))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨θ₀, hθ₀pos, hθ₀⟩ := hev
      let θ : ℝ := min (b / 2) (θ₀ / 2)
      have hθpos : 0 < θ := lt_min (by linarith) (by linarith)
      have hθlt : θ < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      -- Lower bound on [b - θ, b)
      have hnear : ∀ x ∈ Ico (b - θ) b,
          (deriv (potential γ) b / 2) * (b - x) ≤ potential γ b - potential γ x := by
        intro x hx
        have ht_neg : x - b < 0 := by linarith [hx.2]
        have hdist : dist (x - b) 0 < θ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
          have : θ ≤ θ₀ / 2 := min_le_right _ _
          linarith [hx.1]
        have hval := hθ₀ hdist ht_neg
        simp only [smul_eq_mul, add_sub_cancel] at hval
        have h1 : (deriv (potential γ) b / 2) < (potential γ x - potential γ b) / (x - b) := by
          simpa [div_eq_inv_mul] using hval
        have h2 : (potential γ x - potential γ b) / (x - b) =
            (potential γ b - potential γ x) / (b - x) := by
          have hne : b - x ≠ 0 := by linarith [hx.2]
          have hne' : x - b ≠ 0 := by linarith [hx.2]
          field_simp; ring
        rw [h2] at h1
        exact ((lt_div_iff₀ (by linarith [hx.2])).1 h1).le
      -- Lower bound on [0, b - θ]
      have hcomp_b : IsCompact (Icc (0 : ℝ) (b - θ)) := isCompact_Icc
      obtain ⟨x0, hx0_mem, hx0_min⟩ := hcomp_b.exists_isMinOn ⟨0, le_rfl, by linarith⟩
        (continuous_const.sub (continuous_potential γ hγ0)).continuousOn
      have hm_pos : 0 < potential γ b - potential γ x0 := by
        rcases eq_or_lt_of_le hx0_mem.1 with h0 | hpos
        · rw [← h0]; linarith
        · have hlt_b : potential γ x0 < potential γ b := by
            by_cases hle : x0 ≤ a - η
            · exact lt_of_le_of_lt (hxl_max ⟨hpos.le, hle⟩) hpot_b_gt_xl
            · push Not at hle
              exact hpot_strictMono ⟨hle.le, (lt_of_le_of_lt hx0_mem.2 (by linarith)).trans hb_lt |>.le⟩
                ⟨hb_gt.le, hb_lt.le⟩ (lt_of_le_of_lt hx0_mem.2 (by linarith))
          linarith
      let c_b : ℝ := min (deriv (potential γ) b / 2) ((potential γ b - potential γ x0) / b)
      have hcb_pos : 0 < c_b := lt_min (half_pos hderiv_b) (div_pos hm_pos hb_pos)
      have hglobal : ∀ x ∈ Ioo 0 b, c_b * (b - x) ≤ potential γ b - potential γ x := by
        intro x hx
        by_cases hle : x ≤ b - θ
        · have h1 : potential γ b - potential γ x0 ≤ potential γ b - potential γ x :=
            hx0_min ⟨hx.1.le, hle⟩
          have h2 : c_b * (b - x) ≤ ((potential γ b - potential γ x0) / b) * b :=
            mul_le_mul (min_le_right _ _) (by linarith [hx.1]) (by linarith [hx.2])
              (div_nonneg hm_pos.le hb_pos.le)
          rw [div_mul_cancel₀ _ hb_pos.ne'] at h2
          linarith
        · push Not at hle
          have h1 := hnear x ⟨hle.le, hx.2⟩
          have h2 := mul_le_mul_of_nonneg_right (min_le_left (deriv (potential γ) b / 2)
            ((potential γ b - potential γ x0) / b)) (by linarith [hx.2] : 0 ≤ b - x)
          linarith
      -- Majorant: C_b * (b - x)^(-1/2)
      let C_b : ℝ := 1 / Real.sqrt (2 * c_b)
      have hdom_int : IntegrableOn (fun x : ℝ => C_b * (b - x) ^ (-(1 / 2 : ℝ))) (Ioo 0 b) := by
        have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 b :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h2 : IntervalIntegrable (fun x : ℝ => (b - x) ^ (-(1 / 2 : ℝ))) volume 0 b := by
          have := h1.comp_sub_left b
          simpa [sub_self, sub_zero] using this.symm
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le] at h2
        exact h2.const_mul C_b
      have hmeas_b : AEStronglyMeasurable (timeIntegrand γ (potential γ b))
          (volume.restrict (Ioo 0 b)) := by
        have hcont : ContinuousOn (timeIntegrand γ (potential γ b)) (Ioo 0 b) := by
          unfold timeIntegrand
          refine continuousOn_const.div
            ((continuousOn_const.mul (continuousOn_const.sub
              (continuous_potential γ hγ0).continuousOn)).sqrt) fun x hx => ?_
          have hpos : 0 < potential γ b - potential γ x :=
            lt_of_lt_of_le (mul_pos hcb_pos (by linarith [hx.2])) (hglobal x hx)
          exact (Real.sqrt_pos.2 (by linarith)).ne'
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      refine hdom_int.mono' hmeas_b ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hbx : 0 < b - x := by linarith [hx.2]
      have hdiff_pos : 0 < potential γ b - potential γ x :=
        lt_of_lt_of_le (mul_pos hcb_pos hbx) (hglobal x hx)
      rw [Real.norm_of_nonneg (by unfold timeIntegrand; positivity)]
      unfold timeIntegrand
      have hsqrt_ge : Real.sqrt (2 * c_b) * Real.sqrt (b - x) ≤
          Real.sqrt (2 * (potential γ b - potential γ x)) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith [hglobal x hx])
      have hpow_eq : (b - x) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (b - x))⁻¹ := by
        rw [Real.rpow_neg hbx.le, Real.sqrt_eq_rpow]
      rw [hpow_eq]
      calc 1 / Real.sqrt (2 * (potential γ b - potential γ x))
          ≤ 1 / (Real.sqrt (2 * c_b) * Real.sqrt (b - x)) :=
            one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hbx))
              hsqrt_ge
        _ = C_b * (Real.sqrt (b - x))⁻¹ := by dsimp [C_b]; field_simp
    -- Lower bound on ∫ x in Ioo 0 b, timeIntegrand γ (potential γ b) x
    have hint_lower : c * Real.log (η / gap) ≤ ∫ x in Ioo 0 b, timeIntegrand γ (potential γ b) x := by
      have hsub : Ioo (a - η) b ⊆ Ioo 0 b := fun x hx => ⟨by linarith [hx.1], hx.2⟩
      have hnonneg : ∀ x ∈ Ioo 0 b, 0 ≤ timeIntegrand γ (potential γ b) x := fun x _ => by
        unfold timeIntegrand; positivity
      have h1 : ∫ x in Ioo (a - η) b, timeIntegrand γ (potential γ b) x ≤
          ∫ x in Ioo 0 b, timeIntegrand γ (potential γ b) x :=
        setIntegral_mono_set hint_b (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)
          (Eventually.of_forall hsub)
      have h2_int : IntegrableOn (fun x : ℝ => c * (a - x)⁻¹) (Ioo (a - η) b) := by
        have hcont : ContinuousOn (fun x : ℝ => c * (a - x)⁻¹) (Icc (a - η) b) :=
          continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
            fun x hx => by simp only [Pi.sub_apply, id_eq]; linarith [hx.2])
        exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have h2_le : ∀ x ∈ Ioo (a - η) b,
          c * (a - x)⁻¹ ≤ timeIntegrand γ (potential γ b) x := by
        intro x hx
        have hxpos : 0 < x := by linarith [hx.1]
        have hxlt_a : x < a := lt_trans hx.2 hb_lt
        have hpot_x_lt_b : potential γ x < potential γ b :=
          hpot_strictMono ⟨hx.1.le, hxlt_a.le⟩ ⟨hb_gt.le, hb_lt.le⟩ hx.2
        have hdiff_pos : 0 < potential γ b - potential γ x := by linarith
        have hga_le : g a ≤ g x := by
          have h1' : g a ^ γ < g x ^ γ := by
            have := hlt_on x ⟨hxpos, hxlt_a⟩
            simp only [potential_eq] at this; linarith
          by_contra hlt; push Not at hlt
          have := Real.rpow_le_rpow (g_pos x hxpos).le hlt.le hγ0.le
          linarith
        have hdiff_le : potential γ b - potential γ x ≤ C₀ * (a - x) ^ 2 := by
          have := sub_potential_le_sq hγ0 hγ1 ha_pos hg'a hxlt_a.le hga_le
          linarith
        have hsqrt_le : Real.sqrt (2 * (potential γ b - potential γ x)) ≤
            Real.sqrt (2 * C₀) * (a - x) := by
          calc Real.sqrt (2 * (potential γ b - potential γ x))
              ≤ Real.sqrt (2 * C₀ * (a - x) ^ 2) := Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt (2 * C₀) * Real.sqrt ((a - x) ^ 2) :=
                Real.sqrt_mul (by positivity) _
            _ = Real.sqrt (2 * C₀) * (a - x) := by
                rw [Real.sqrt_sq (by linarith)]
        have hsqrt_pos : 0 < Real.sqrt (2 * (potential γ b - potential γ x)) :=
          Real.sqrt_pos.2 (by linarith)
        unfold timeIntegrand
        calc c * (a - x)⁻¹
            = 1 / (Real.sqrt (2 * C₀) * (a - x)) := by dsimp [c]; field_simp
          _ ≤ 1 / Real.sqrt (2 * (potential γ b - potential γ x)) :=
              one_div_le_one_div_of_le hsqrt_pos hsqrt_le
      have h2 : ∫ x in Ioo (a - η) b, c * (a - x)⁻¹ ≤
          ∫ x in Ioo (a - η) b, timeIntegrand γ (potential γ b) x :=
        setIntegral_mono_on h2_int (hint_b.mono_set hsub) measurableSet_Ioo h2_le
      have h3' : ∫ x in Ioo (a - η) b, c * (a - x)⁻¹ = c * Real.log (η / gap) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hb_gt.le,
          intervalIntegral.integral_const_mul]
        have hsub_eq : ∫ x in (a - η)..b, (a - x)⁻¹ = ∫ t in gap..η, t⁻¹ := by
          have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) a (a := a - η) (b := b)
          simp only [b, sub_sub_cancel] at this
          exact this
        rw [hsub_eq, integral_inv_of_pos hgap_pos hηpos]
      linarith
    have hlog_ge : target ≤ Real.log (η / gap) := by
      have hgap_le : gap ≤ η * Real.exp (-target) := min_le_right _ _
      have hdiv : Real.exp target ≤ η / gap := by
        rw [le_div_iff₀ hgap_pos]
        have h1 : Real.exp target * gap ≤ Real.exp target * (η * Real.exp (-target)) :=
          mul_le_mul_of_nonneg_left hgap_le (Real.exp_pos _).le
        have h2 : Real.exp target * (η * Real.exp (-target)) = η := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        linarith
      calc target = Real.log (Real.exp target) := (Real.log_exp target).symm
        _ ≤ Real.log (η / gap) := Real.log_le_log (Real.exp_pos _) hdiv
    have habs_ge : |potential γ a| ^ p ≤ |potential γ b| ^ p := by
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp
      rw [abs_of_neg hpot_neg, abs_of_neg hpot_b_neg]
      linarith
    have hprod : M < |potential γ b| ^ p * ∫ x in Ioo 0 b, timeIntegrand γ (potential γ b) x := by
      have h1 : |potential γ a| ^ p * (c * target) ≤
          |potential γ b| ^ p * ∫ x in Ioo 0 b, timeIntegrand γ (potential γ b) x := by
        have hct : 0 ≤ c * target := by
          have : 0 < target := by dsimp [target]; positivity
          positivity
        exact mul_le_mul habs_ge (le_trans (mul_le_mul_of_nonneg_left hlog_ge hc.le) hint_lower)
          hct (Real.rpow_nonneg (abs_nonneg _) _)
      have h2 : |potential γ a| ^ p * (c * target) = M + |potential γ a| ^ p * c := by
        dsimp [target]
        have hne : |potential γ a| ^ p * c ≠ 0 := mul_ne_zero hpot_abs_pos.ne' hc.ne'
        field_simp
      have h3 : 0 < |potential γ a| ^ p * c := mul_pos hpot_abs_pos hc
      linarith
    exact ⟨potential γ b, b, hpot_b_gt_0, hpot_b_gt_δ, hpot_b_neg, hftp_b, hderiv_b, hint_b, hprod⟩
