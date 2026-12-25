import OMAStatements.S_mo_233457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  let P : ℕ → ℕ := fun n => ∏ k ∈ Finset.range n, (q ^ n - q ^ k)
  have hP_pos : ∀ n : ℕ, 0 < P n := by
    intro n
    apply Finset.prod_pos
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have : q ^ k < q ^ n := Nat.pow_lt_pow_right (by omega) hkn
    omega
  have hP_cast : ∀ n : ℕ,
      (P n : ℝ) = ∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k) := by
    intro n
    simp only [P, Nat.cast_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hle : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) hkn.le
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  have hP_succ : ∀ n : ℕ, P (n + 1) = (q ^ (n + 1) - 1) * q ^ n * P n := by
    intro n
    simp only [P, Finset.prod_range_succ']
    rw [pow_zero]
    have hsub : ∀ k ∈ Finset.range n, q ^ (n + 1) - q ^ (k + 1) = q * (q ^ n - q ^ k) := by
      intro k hk
      rw [pow_succ' q n, pow_succ' q k, ← Nat.mul_sub_left_distrib]
    rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    ring
  have hP_dvd : ∀ m n : ℕ, m ≤ n → P m ∣ P n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact dvd_rfl
    | succ k _ ih =>
      rw [hP_succ k]
      exact dvd_mul_of_dvd_right ih _
  have hP_grow_step : ∀ N m : ℕ, P N * (q ^ N * (q ^ (N + 1) - 1)) ^ m ≤ P (N + m) := by
    intro N m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hP_succ (N + m)]
      have h1 : q ^ (N + 1) - 1 ≤ q ^ (N + m + 1) - 1 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ q) (show N + 1 ≤ N + m + 1 by omega)
        omega
      have h2 : q ^ N ≤ q ^ (N + m) := Nat.pow_le_pow_right (by omega) (by omega)
      calc P N * (q ^ N * (q ^ (N + 1) - 1)) ^ (m + 1)
          = (q ^ (N + 1) - 1) * q ^ N * (P N * (q ^ N * (q ^ (N + 1) - 1)) ^ m) := by ring
        _ ≤ (q ^ (N + m + 1) - 1) * q ^ (N + m) * P (N + m) := by gcongr
  have hsum_term : ∀ n : ℕ,
      1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)) = (1 : ℝ) / (P n : ℝ) := by
    intro n; rw [← hP_cast n]
  have hsummable : Summable (fun n : ℕ => (1 : ℝ) / (P n : ℝ)) := by
    have hgeom : Summable (fun n : ℕ => 2 * ((1 : ℝ) / 2) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have hge : 2 ^ n ≤ 2 * P n := by
      induction n with
      | zero => simp [P]
      | succ k ih =>
        cases k with
        | zero =>
          rw [hP_succ 0]
          have : 1 ≤ q - 1 := by omega
          simp [P]; omega
        | succ m =>
          rw [hP_succ (m + 1)]
          have hm1 : 2 ≤ q ^ (m + 1) := calc 2 ≤ q := hq
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hm2 : 1 ≤ q ^ (m + 1 + 1) - 1 := by
            have : 2 ≤ q ^ (m + 1 + 1) := calc 2 ≤ q := hq
              _ = q ^ 1 := (pow_one q).symm
              _ ≤ q ^ (m + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hfac : 2 ≤ (q ^ (m + 1 + 1) - 1) * q ^ (m + 1) := by nlinarith
          calc 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
            _ ≤ ((q ^ (m + 1 + 1) - 1) * q ^ (m + 1)) * (2 * P (m + 1)) := Nat.mul_le_mul hfac ih
            _ = 2 * ((q ^ (m + 1 + 1) - 1) * q ^ (m + 1) * P (m + 1)) := by ring
    have hgeR : (2 : ℝ) ^ n ≤ 2 * (P n : ℝ) := by exact_mod_cast hge
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by exact_mod_cast hP_pos n) (by positivity)]
    linarith
  simp_rw [hsum_term]
  rintro ⟨r, hr⟩
  set b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  set N : ℕ := b + 2
  set R : ℕ := q ^ N * (q ^ (N + 1) - 1)
  have hR_gt : b + 2 ≤ R := by
    have hqN : N < q ^ N := Nat.lt_pow_self (by omega : 1 < q)
    have h1 : 1 ≤ q ^ (N + 1) - 1 := by
      have : 2 ≤ q ^ (N + 1) := calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc b + 2 = N := rfl
      _ ≤ q ^ N := hqN.le
      _ = q ^ N * 1 := (mul_one _).symm
      _ ≤ q ^ N * (q ^ (N + 1) - 1) := Nat.mul_le_mul_left _ h1
  have hR_gt2 : 2 ≤ R := by omega
  have hsplit : ∑' n : ℕ, (1 : ℝ) / (P n : ℝ) =
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (P n : ℝ)) +
      (∑' m : ℕ, (1 : ℝ) / (P (N + 1 + m) : ℝ)) := by
    have := hsummable.sum_add_tsum_nat_add (N + 1)
    rw [← this]
    congr 1
    exact tsum_congr fun m => by rw [show N + 1 + m = m + (N + 1) by omega]
  set intPart : ℤ :=
    r.num * (P N : ℤ) - (b : ℤ) * ∑ n ∈ Finset.range (N + 1), ((P N / P n : ℕ) : ℤ)
  have hint_eq :
      (intPart : ℝ) = (b : ℝ) * (P N : ℝ) * ∑' m : ℕ, (1 : ℝ) / (P (N + 1 + m) : ℝ) := by
    have hrat : (b : ℝ) * (r : ℝ) = (r.num : ℝ) := by
      rw [Rat.cast_def]
      field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast hb_pos.ne']
      dsimp [b]; ring
    have hsum_int :
        (P N : ℝ) * ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (P n : ℝ) =
        ∑ n ∈ Finset.range (N + 1), ((P N / P n : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ N := by have := Finset.mem_range.mp hn; omega
      have hdvd : P n ∣ P N := hP_dvd n N hle
      have hPn : (P n : ℝ) ≠ 0 := by exact_mod_cast (hP_pos n).ne'
      have hmul : (P N / P n : ℕ) * P n = P N := Nat.div_mul_cancel hdvd
      have hmulR : ((P N / P n : ℕ) : ℝ) * (P n : ℝ) = (P N : ℝ) := by exact_mod_cast hmul
      field_simp [hPn]
      linarith
    have hcast : (intPart : ℝ) =
        (r.num : ℝ) * (P N : ℝ) - (b : ℝ) * ∑ n ∈ Finset.range (N + 1), ((P N / P n : ℕ) : ℝ) := by
      simp only [intPart]; push_cast; rfl
    rw [hcast, ← hsum_int, ← hrat, hr, hsplit]
    ring
  have htail_pos : 0 < (b : ℝ) * (P N : ℝ) * ∑' m : ℕ, (1 : ℝ) / (P (N + 1 + m) : ℝ) := by
    have hts : 0 < ∑' m : ℕ, (1 : ℝ) / (P (N + 1 + m) : ℝ) := by
      have hs : Summable (fun m : ℕ => (1 : ℝ) / (P (N + 1 + m) : ℝ)) := by
        exact ((summable_nat_add_iff (N + 1)).mpr hsummable).congr fun m => by rw [show m + (N + 1) = N + 1 + m by omega]
      exact hs.tsum_pos (fun m => by positivity) 0 (by have := hP_pos (N + 1 + 0); positivity)
    have hPN := hP_pos N
    positivity
  have htail_lt1 : (b : ℝ) * (P N : ℝ) * ∑' m : ℕ, (1 : ℝ) / (P (N + 1 + m) : ℝ) < 1 := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
    have hgeom : Summable (fun m : ℕ => (1 / (R : ℝ)) ^ (m + 1)) :=
      (summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hR_pos]; exact hR_gt1)).comp_injective
        Nat.succ_injective
    have hs : Summable (fun m : ℕ => (P N : ℝ) / (P (N + 1 + m) : ℝ)) := by
      exact (((summable_nat_add_iff (N + 1)).mpr hsummable).mul_left (P N : ℝ)).congr fun m => by
        rw [mul_one_div, show m + (N + 1) = N + 1 + m by omega]
    have hle_sum : ∑' m : ℕ, (P N : ℝ) / (P (N + 1 + m) : ℝ) ≤
        ∑' m : ℕ, (1 / (R : ℝ)) ^ (m + 1) := by
      refine Summable.tsum_le_tsum (fun m => ?_) hs hgeom
      have hg : P N * R ^ (m + 1) ≤ P (N + 1 + m) := by
        have := hP_grow_step N (m + 1)
        rwa [show N + (m + 1) = N + 1 + m by omega] at this
      have hgR : (P N : ℝ) * (R : ℝ) ^ (m + 1) ≤ (P (N + 1 + m) : ℝ) := by exact_mod_cast hg
      rw [one_div_pow, div_le_div_iff₀ (by exact_mod_cast hP_pos (N + 1 + m)) (by positivity)]
      linarith
    have hgeom_val : ∑' m : ℕ, (1 / (R : ℝ)) ^ (m + 1) = 1 / ((R : ℝ) - 1) := by
      have h0 : ∑' m : ℕ, (1 / (R : ℝ)) ^ m = (1 - 1 / (R : ℝ))⁻¹ :=
        tsum_geometric_of_lt_one (by positivity) (by rw [div_lt_one hR_pos]; exact hR_gt1)
      have hmul : ∑' m : ℕ, (1 / (R : ℝ)) ^ (m + 1) = (1 / (R : ℝ)) * ∑' m : ℕ, (1 / (R : ℝ)) ^ m := by
        rw [← tsum_mul_left]; exact tsum_congr fun m => by ring
      rw [hmul, h0]
      field_simp [hR_pos.ne', show (R : ℝ) - 1 ≠ 0 by linarith]
    have hrewrite : (b : ℝ) * (P N : ℝ) * ∑' m : ℕ, (1 : ℝ) / (P (N + 1 + m) : ℝ) =
        (b : ℝ) * ∑' m : ℕ, (P N : ℝ) / (P (N + 1 + m) : ℝ) := by
      rw [mul_assoc, ← tsum_mul_left]; exact congrArg ((b : ℝ) * ·) (tsum_congr fun m => by ring)
    rw [hrewrite]
    calc (b : ℝ) * ∑' m : ℕ, (P N : ℝ) / (P (N + 1 + m) : ℝ)
        ≤ (b : ℝ) * (1 / ((R : ℝ) - 1)) := by
            gcongr; exact hle_sum.trans hgeom_val.le
      _ = (b : ℝ) / ((R : ℝ) - 1) := by ring
      _ < 1 := by
          rw [div_lt_one (by linarith)]
          have : (b : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast hR_gt
          linarith
  have h1 : (0 : ℤ) < intPart := by exact_mod_cast (hint_eq.symm ▸ htail_pos)
  have h2 : intPart < (1 : ℤ) := by exact_mod_cast (hint_eq.symm ▸ htail_lt1)
  omega
