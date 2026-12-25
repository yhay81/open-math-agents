import OMAStatements.S_mo_88873
import Mathlib

namespace OMA.S_mo_88873.Proof

private def kOf (s i : ℕ) : ℤ :=
  let h : ℤ := (s % 2 : ℕ)
  let q : ℤ := ((s : ℤ) * (i : ℤ) - 70 * h + 70) / 140
  2 * q + h

private def resOf (s i : ℕ) : ℤ :=
  70 * kOf s i - (s : ℤ) * (i : ℤ)

private def incOf (s i : ℕ) (d : ℤ) : ℤ :=
  280 * d * (resOf s i + 70 * d)

private def minSumAux (s : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => minSumAux s n + (resOf s n) ^ 2

private def minSumOf (s : ℕ) : ℤ := minSumAux s 25

private def dotKAux (s : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => dotKAux s n + kOf s n * (n : ℤ)

private def dotKOf (s : ℕ) : ℤ := dotKAux s 25 - 70 * (s : ℤ)

private lemma minSumOf_eq (s : ℕ) : minSumOf s = ∑ i : Fin 25, (resOf s i.1) ^ 2 := by
  have h : ∀ n : ℕ, minSumAux s n = ∑ i ∈ Finset.range n, (resOf s i) ^ 2 := fun n => by
    induction n with
    | zero => simp [minSumAux]
    | succ n ih => simp [minSumAux, ih, Finset.sum_range_succ]
  rw [minSumOf, h, Fin.sum_univ_eq_sum_range (fun i => (resOf s i) ^ 2)]

private lemma dotKOf_eq (s : ℕ) :
    dotKOf s = (∑ i : Fin 25, kOf s i.1 * (i.1 : ℤ)) - 70 * (s : ℤ) := by
  have h : ∀ n : ℕ, dotKAux s n = ∑ i ∈ Finset.range n, kOf s i * (i : ℤ) := fun n => by
    induction n with
    | zero => simp [dotKAux]
    | succ n ih => simp [dotKAux, ih, Finset.sum_range_succ]
  rw [dotKOf, h, Fin.sum_univ_eq_sum_range (fun i => kOf s i * (i : ℤ))]

private def canSolveFrom (s : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, rem, dot => rem == 0 && dot == 0
  | n + 1, rem, dot =>
    let i := 24 - n
    if rem < 0 then false
    else
      let r := resOf s i
      let inc1 : ℤ := 280 * (r + 70)
      let incm : ℤ := 280 * (70 - r)
      canSolveFrom s n rem dot ||
      (inc1 ≤ rem && canSolveFrom s n (rem - inc1) (dot + (i : ℤ))) ||
      (incm ≤ rem && canSolveFrom s n (rem - incm) (dot - (i : ℤ)))

private def checkS (s : ℕ) : Bool :=
  canSolveFrom s 25 (39200 - minSumOf s) (dotKOf s / 2)

private lemma resOf_bounds (s i : ℕ) : -70 ≤ resOf s i ∧ resOf s i ≤ 70 := by
  unfold resOf kOf
  set h : ℤ := ((s % 2 : ℕ) : ℤ)
  set x : ℤ := (s : ℤ) * (i : ℤ) - 70 * h + 70
  have hdiv : 140 * (x / 140) + x % 140 = x := Int.mul_ediv_add_emod x 140
  have hm0 : 0 ≤ x % 140 := Int.emod_nonneg x (by norm_num)
  have hm1 : x % 140 < 140 := Int.emod_lt_of_pos x (by norm_num)
  dsimp only
  omega

private lemma kOf_mod (s i : ℕ) : kOf s i % 2 = (s : ℤ) % 2 := by
  unfold kOf
  dsimp only
  set h : ℤ := ((s % 2 : ℕ) : ℤ)
  set q : ℤ := ((s : ℤ) * (i : ℤ) - 70 * h + 70) / 140
  have hh : h = (s : ℤ) % 2 := by dsimp [h]
  rw [hh]
  omega

private lemma minSumOf_pos_of_ne_zero (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 70) :
    0 < minSumOf s := by
  have hcheck : ∀ t : Fin 71, 1 ≤ t.1 → 0 < minSumOf t.1 := by decide
  exact hcheck ⟨s, by omega⟩ hs1

private lemma minSumOf_gt_or_small : ∀ t : Fin 71, 3 ≤ t.1 →
    39200 < minSumOf t.1 ∨
    t.1 = 5 ∨ t.1 = 6 ∨ t.1 = 8 ∨ t.1 = 12 ∨ t.1 = 14 ∨ t.1 = 18 ∨ t.1 = 20 ∨
    t.1 = 24 ∨ t.1 = 28 ∨ t.1 = 30 ∨ t.1 = 36 ∨ t.1 = 40 ∨ t.1 = 42 ∨
    t.1 = 46 ∨ t.1 = 56 ∨ t.1 = 60 ∨ t.1 = 68 := by
  decide

private lemma checkS_5 : checkS 5 = false := by decide
private lemma checkS_6 : checkS 6 = false := by decide
private lemma checkS_8 : checkS 8 = false := by decide
private lemma checkS_12 : checkS 12 = false := by decide
private lemma checkS_14 : checkS 14 = false := by decide
private lemma checkS_18 : checkS 18 = false := by decide
private lemma checkS_20 : checkS 20 = false := by decide
private lemma checkS_24 : checkS 24 = false := by decide
private lemma checkS_28 : checkS 28 = false := by decide
private lemma checkS_30 : checkS 30 = false := by decide
private lemma checkS_36 : checkS 36 = false := by decide
private lemma checkS_40 : checkS 40 = false := by decide
private lemma checkS_42 : checkS 42 = false := by decide
private lemma checkS_46 : checkS 46 = false := by decide
private lemma checkS_56 : checkS 56 = false := by decide
private lemma checkS_60 : checkS 60 = false := by decide
private lemma checkS_68 : checkS 68 = false := by decide

private lemma sq_diff_eq (s i : ℕ) (u : ℤ) (hmod : u % 2 = (s : ℤ) % 2) :
    (70 * u - (s : ℤ) * (i : ℤ)) ^ 2 - (resOf s i) ^ 2 = incOf s i ((u - kOf s i) / 2) := by
  have hk := kOf_mod s i
  set d : ℤ := (u - kOf s i) / 2
  have hu : u = kOf s i + 2 * d := by omega
  rw [hu]
  unfold incOf resOf
  ring

private lemma incOf_nonneg (s i : ℕ) (d : ℤ) : 0 ≤ incOf s i d := by
  have ⟨hlo, hhi⟩ := resOf_bounds s i
  unfold incOf
  rcases le_or_gt d 0 with h | h
  · rcases eq_or_lt_of_le h with rfl | hneg
    · simp
    · nlinarith
  · nlinarith

private lemma incOf_ge_of_abs_ge_two (s i : ℕ) (d : ℤ) (hd : 2 ≤ d ∨ d ≤ -2) :
    39200 ≤ incOf s i d := by
  have ⟨hlo, hhi⟩ := resOf_bounds s i
  unfold incOf
  rcases hd with h | h <;> nlinarith

private lemma canSolveFrom_complete (s : ℕ) : ∀ (n : ℕ) (rem dot : ℤ) (u : Fin 25 → ℤ),
    n ≤ 25 →
    rem < 39200 →
    (∀ i : Fin 25, 25 - n ≤ i.1 → u i % 2 = (s : ℤ) % 2) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin 25 => 25 - n ≤ i.1),
      ((70 * u i - (s : ℤ) * (i.1 : ℤ)) ^ 2 - (resOf s i.1) ^ 2)) = rem →
    (∑ i ∈ Finset.univ.filter (fun i : Fin 25 => 25 - n ≤ i.1),
      ((u i - kOf s i.1) / 2 * (i.1 : ℤ))) = -dot →
    canSolveFrom s n rem dot = true := by
  intro n
  induction n with
  | zero =>
    intro rem dot u _ _ _ hrem hdot
    have hempty : Finset.univ.filter (fun i : Fin 25 => 25 - 0 ≤ i.1) = ∅ := by
      ext i; simp
    rw [hempty, Finset.sum_empty] at hrem hdot
    have hr0 : rem = 0 := hrem.symm
    have hd0 : dot = 0 := by omega
    simp [canSolveFrom, hr0, hd0]
  | succ n ih =>
    intro rem dot u hn hrem_lt hmod hrem hdot
    let i0 : Fin 25 := ⟨24 - n, by omega⟩
    have hsplit : Finset.univ.filter (fun i : Fin 25 => 25 - (n + 1) ≤ i.1) =
        insert i0 (Finset.univ.filter (fun i : Fin 25 => 25 - n ≤ i.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        i0, Fin.ext_iff]; omega
    have hnotmem : i0 ∉ Finset.univ.filter (fun i : Fin 25 => 25 - n ≤ i.1) := by
      simp [i0]; omega
    rw [hsplit, Finset.sum_insert hnotmem] at hrem hdot
    have hnn_term : ∀ i : Fin 25, 25 - (n + 1) ≤ i.1 →
        0 ≤ (70 * u i - (s : ℤ) * (i.1 : ℤ)) ^ 2 - (resOf s i.1) ^ 2 := by
      intro i hi
      rw [sq_diff_eq s i.1 (u i) (hmod i hi)]
      exact incOf_nonneg s i.1 _
    have hnn_rest : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 25 => 25 - n ≤ i.1),
        ((70 * u i - (s : ℤ) * (i.1 : ℤ)) ^ 2 - (resOf s i.1) ^ 2) :=
      Finset.sum_nonneg fun i hi => hnn_term i (by simp at hi; omega)
    have hi0_in : 25 - (n + 1) ≤ i0.1 := by dsimp [i0]; omega
    have hnn_i0 : 0 ≤ (70 * u i0 - (s : ℤ) * (i0.1 : ℤ)) ^ 2 - (resOf s i0.1) ^ 2 :=
      hnn_term i0 hi0_in
    have hrem_nn : 0 ≤ rem := by omega
    have hi0_le_rem : incOf s i0.1 ((u i0 - kOf s i0.1) / 2) ≤ rem := by
      rw [← sq_diff_eq s i0.1 (u i0) (hmod i0 hi0_in)]
      omega
    have hd_cases : (u i0 - kOf s i0.1) / 2 = 0 ∨
        (u i0 - kOf s i0.1) / 2 = 1 ∨ (u i0 - kOf s i0.1) / 2 = -1 := by
      by_contra h
      push Not at h
      have hge2 : 2 ≤ (u i0 - kOf s i0.1) / 2 ∨ (u i0 - kOf s i0.1) / 2 ≤ -2 := by omega
      have := incOf_ge_of_abs_ge_two s i0.1 _ hge2
      omega
    have hmod_rest : ∀ i : Fin 25, 25 - n ≤ i.1 → u i % 2 = (s : ℤ) % 2 :=
      fun i hi => hmod i (by omega)
    unfold canSolveFrom
    rw [if_neg (not_lt.2 hrem_nn)]
    have hi0_val : i0.1 = 24 - n := rfl
    have hinc_eq0 : incOf s (24 - n) 0 = 0 := by unfold incOf; ring
    have hinc_eq1 : incOf s (24 - n) 1 = 280 * (resOf s (24 - n) + 70) := by unfold incOf; ring
    have hinc_eqm : incOf s (24 - n) (-1) = 280 * (70 - resOf s (24 - n)) := by unfold incOf; ring
    rcases hd_cases with hd | hd | hd
    · have hterm0 : (70 * u i0 - (s : ℤ) * (i0.1 : ℤ)) ^ 2 - (resOf s i0.1) ^ 2 = 0 := by
        rw [sq_diff_eq s i0.1 (u i0) (hmod i0 hi0_in), hd, hi0_val, hinc_eq0]
      have hrec := ih rem dot u (by omega) hrem_lt hmod_rest (by omega)
        (by rw [hd, zero_mul, zero_add] at hdot; exact hdot)
      simp [hrec]
    · have hterm1 : (70 * u i0 - (s : ℤ) * (i0.1 : ℤ)) ^ 2 - (resOf s i0.1) ^ 2 =
          280 * (resOf s (24 - n) + 70) := by
        rw [sq_diff_eq s i0.1 (u i0) (hmod i0 hi0_in), hd, hi0_val, hinc_eq1]
      have hinc_le : 280 * (resOf s (24 - n) + 70) ≤ rem := by rw [← hterm1]; omega
      have hinc_nn : 0 ≤ 280 * (resOf s (24 - n) + 70) := by
        rw [← hinc_eq1]; exact incOf_nonneg s (24 - n) 1
      have hrec := ih (rem - 280 * (resOf s (24 - n) + 70)) (dot + (24 - n : ℕ)) u
        (by omega) (by omega) hmod_rest (by omega)
        (by rw [hd, one_mul, hi0_val] at hdot; omega)
      simp [hinc_le, hrec]
    · have htermm : (70 * u i0 - (s : ℤ) * (i0.1 : ℤ)) ^ 2 - (resOf s i0.1) ^ 2 =
          280 * (70 - resOf s (24 - n)) := by
        rw [sq_diff_eq s i0.1 (u i0) (hmod i0 hi0_in), hd, hi0_val, hinc_eqm]
      have hinc_le : 280 * (70 - resOf s (24 - n)) ≤ rem := by rw [← htermm]; omega
      have hinc_nn : 0 ≤ 280 * (70 - resOf s (24 - n)) := by
        rw [← hinc_eqm]; exact incOf_nonneg s (24 - n) (-1)
      have hrec := ih (rem - 280 * (70 - resOf s (24 - n))) (dot - (24 - n : ℕ)) u
        (by omega) (by omega) hmod_rest (by omega)
        (by rw [hd, neg_one_mul, hi0_val] at hdot; omega)
      simp [hinc_le, hrec]

private lemma sum_fin25_val_rat : ∑ i : Fin 25, (i.1 : ℚ) = 300 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ))]
  norm_num [Finset.sum_range_succ]

private lemma sum_fin25_sq_rat : ∑ i : Fin 25, (i.1 : ℚ) ^ 2 = 4900 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ) ^ 2)]
  norm_num [Finset.sum_range_succ]

private lemma sum_fin25_sq_int : ∑ i : Fin 25, (i.1 : ℤ) ^ 2 = 4900 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ) ^ 2)]
  norm_num [Finset.sum_range_succ]

private lemma weyl_last : weyl (Fin.last 25) = 70 := Fin.snoc_last _ _

private lemma weyl_castSucc (i : Fin 25) : weyl i.castSucc = (i.1 : ℚ) := Fin.snoc_castSucc _ _ i

private lemma inII_weyl : InII weyl := by
  refine ⟨Or.inl fun i => ?_, 115, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨70, by rw [weyl_last]; norm_num⟩
    · exact ⟨j.1, by rw [weyl_castSucc]; norm_num⟩
  · simp only [weyl_castSucc, weyl_last, sum_fin25_val_rat]; norm_num

private lemma form_weyl_weyl : form weyl weyl = 0 := by
  simp only [form, weyl_castSucc, weyl_last, ← sq, sum_fin25_sq_rat]; norm_num

private lemma inII_even (v : Fin 26 → ℚ) (hv : InII v) : ∃ k : ℤ, form v v = 2 * k := by
  rcases hv with ⟨hcoords, m, hm⟩
  rcases hcoords with hint | hhalf
  · choose a ha using hint
    have heq : form v v = (((∑ i : Fin 25, a i.castSucc ^ 2) - a (Fin.last 25) ^ 2 : ℤ) : ℚ) := by
      simp [form, ha, sq]
    have hsum : (∑ i : Fin 25, a i.castSucc) - a (Fin.last 25) = 2 * m := by
      have : (((∑ i : Fin 25, a i.castSucc) - a (Fin.last 25) : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
        simpa [ha] using hm
      exact_mod_cast this
    have hpar : ∀ x : ℤ, 2 ∣ x ^ 2 - x := fun x => by
      rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨2 * t ^ 2 - t, by ring⟩
      · exact ⟨2 * t ^ 2 + t, by ring⟩
    have hdvd : (2 : ℤ) ∣ (∑ i : Fin 25, a i.castSucc ^ 2) - a (Fin.last 25) ^ 2 := by
      have h1 : (2 : ℤ) ∣ (∑ i : Fin 25, (a i.castSucc ^ 2 - a i.castSucc)) :=
        Finset.dvd_sum fun _ _ => hpar _
      have h2 : (2 : ℤ) ∣ a (Fin.last 25) ^ 2 - a (Fin.last 25) := hpar _
      rw [Finset.sum_sub_distrib] at h1
      have h3 : (2 : ℤ) ∣ ((∑ i : Fin 25, a i.castSucc ^ 2) - a (Fin.last 25) ^ 2) -
          ((∑ i : Fin 25, a i.castSucc) - a (Fin.last 25)) := by
        have := dvd_sub h1 h2
        have heq3 : ((∑ i : Fin 25, a i.castSucc ^ 2) - a (Fin.last 25) ^ 2) -
            ((∑ i : Fin 25, a i.castSucc) - a (Fin.last 25)) =
            (∑ i : Fin 25, a i.castSucc ^ 2) - (∑ i : Fin 25, a i.castSucc) -
            (a (Fin.last 25) ^ 2 - a (Fin.last 25)) := by ring
        rw [heq3]; exact this
      rw [hsum] at h3
      have := dvd_add h3 ⟨m, rfl⟩
      have heq4 : (∑ i : Fin 25, a i.castSucc ^ 2) - a (Fin.last 25) ^ 2 =
          ((∑ i : Fin 25, a i.castSucc ^ 2) - a (Fin.last 25) ^ 2 - 2 * m) + 2 * m := by ring
      rw [heq4]; exact this
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, by rw [heq, hk]; push_cast; ring⟩
  · choose a ha using hhalf
    have hterm : ∀ i : Fin 26, v i * v i = ((a i ^ 2 + a i : ℤ) : ℚ) + 1 / 4 := fun i => by
      rw [ha i]; push_cast; ring
    have heq : form v v =
        (((∑ i : Fin 25, (a i.castSucc ^ 2 + a i.castSucc)) -
          (a (Fin.last 25) ^ 2 + a (Fin.last 25)) + 6 : ℤ) : ℚ) := by
      simp only [form, hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
      ring
    have hpar : ∀ x : ℤ, (2 : ℤ) ∣ x ^ 2 + x := fun x => by
      rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨2 * t ^ 2 + t, by ring⟩
      · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    have hdvd : (2 : ℤ) ∣ (∑ i : Fin 25, (a i.castSucc ^ 2 + a i.castSucc)) -
        (a (Fin.last 25) ^ 2 + a (Fin.last 25)) + 6 :=
      dvd_add (dvd_sub (Finset.dvd_sum fun _ _ => hpar _) (hpar _)) ⟨3, by norm_num⟩
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, by rw [heq, hk]; push_cast; ring⟩

private lemma form_weyl_sq_eq (v : Fin 26 → ℚ) (horth : form v weyl = 0) :
    ∑ i : Fin 25, (70 * v i.castSucc - v (Fin.last 25) * (i.1 : ℚ)) ^ 2 =
      4900 * form v v := by
  have hdot : ∑ i : Fin 25, v i.castSucc * (i.1 : ℚ) = 70 * v (Fin.last 25) := by
    simp only [form, weyl_castSucc, weyl_last] at horth
    linarith
  have hexp : ∑ i : Fin 25, (70 * v i.castSucc - v (Fin.last 25) * (i.1 : ℚ)) ^ 2 =
      4900 * (∑ i : Fin 25, v i.castSucc * v i.castSucc) -
      140 * v (Fin.last 25) * (∑ i : Fin 25, v i.castSucc * (i.1 : ℚ)) +
      v (Fin.last 25) ^ 2 * (∑ i : Fin 25, (i.1 : ℚ) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp, hdot, sum_fin25_sq_rat]
  unfold form
  ring

private lemma inII_neg {v : Fin 26 → ℚ} (hv : InII v) : InII (-v) := by
  rcases hv with ⟨hc, m, hm⟩
  refine ⟨?_, -m, ?_⟩
  · rcases hc with hint | hhalf
    · left; intro i; obtain ⟨n, hn⟩ := hint i; exact ⟨-n, by simp [hn]⟩
    · right; intro i; obtain ⟨n, hn⟩ := hhalf i; exact ⟨-n - 1, by simp [hn]; ring⟩
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, Int.cast_neg]
    linarith

private lemma inII_sub_zsmul_weyl {v : Fin 26 → ℚ} (hv : InII v) (q : ℤ) :
    InII (v - (q : ℚ) • weyl) := by
  rcases hv with ⟨hc, m, hm⟩
  have hweyl_int : ∀ i : Fin 26, ∃ n : ℤ, weyl i = n := fun i =>
    Fin.lastCases ⟨70, by rw [weyl_last]; norm_num⟩ (fun j => ⟨j.1, by rw [weyl_castSucc]; norm_num⟩) i
  refine ⟨?_, m - 115 * q, ?_⟩
  · rcases hc with hint | hhalf
    · left; intro i; obtain ⟨n, hn⟩ := hint i; obtain ⟨w, hw⟩ := hweyl_int i
      exact ⟨n - q * w, by simp [hn, hw]⟩
    · right; intro i; obtain ⟨n, hn⟩ := hhalf i; obtain ⟨w, hw⟩ := hweyl_int i
      exact ⟨n - q * w, by simp [hn, hw]; ring⟩
  · have hws : (∑ i : Fin 25, weyl i.castSucc) - weyl (Fin.last 25) = 230 := by
      simp only [weyl_castSucc, weyl_last, sum_fin25_val_rat]; norm_num
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    change (∑ i : Fin 25, v i.castSucc) - (q : ℚ) * (∑ i : Fin 25, weyl i.castSucc) -
      (v (Fin.last 25) - (q : ℚ) * weyl (Fin.last 25)) = 2 * ((m : ℚ) - 115 * (q : ℚ))
    linear_combination hm - (q : ℚ) * hws

private lemma form_sub_weyl_orth {v : Fin 26 → ℚ} (horth : form v weyl = 0) (q : ℤ) :
    form (v - (q : ℚ) • weyl) weyl = 0 := by
  have hww := form_weyl_weyl
  have hl : ∑ i : Fin 25, (v i.castSucc - (q : ℚ) * weyl i.castSucc) * weyl i.castSucc =
      (∑ i : Fin 25, v i.castSucc * weyl i.castSucc) -
      (q : ℚ) * (∑ i : Fin 25, weyl i.castSucc * weyl i.castSucc) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [form, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at horth hww ⊢
  rw [hl]
  change (∑ i : Fin 25, v i.castSucc * weyl i.castSucc) -
    (q : ℚ) * (∑ i : Fin 25, weyl i.castSucc * weyl i.castSucc) -
    (v (Fin.last 25) - (q : ℚ) * weyl (Fin.last 25)) * weyl (Fin.last 25) = 0
  linear_combination horth - (q : ℚ) * hww

private lemma form_sub_weyl_self {v : Fin 26 → ℚ} (horth : form v weyl = 0) (q : ℤ) :
    form (v - (q : ℚ) • weyl) (v - (q : ℚ) • weyl) = form v v := by
  have hww := form_weyl_weyl
  have h1 : form (v - (q : ℚ) • weyl) (v - (q : ℚ) • weyl) =
      form v v - 2 * (q : ℚ) * form v weyl + (q : ℚ) ^ 2 * form weyl weyl := by
    simp only [form, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i : Fin 25, (v i.castSucc - (q : ℚ) * weyl i.castSucc) *
        (v i.castSucc - (q : ℚ) * weyl i.castSucc) =
        (∑ i : Fin 25, v i.castSucc * v i.castSucc) -
        2 * (q : ℚ) * (∑ i : Fin 25, v i.castSucc * weyl i.castSucc) +
        (q : ℚ) ^ 2 * (∑ i : Fin 25, weyl i.castSucc * weyl i.castSucc) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  rw [h1, horth, hww]; ring

private lemma no_norm_two (v : Fin 26 → ℚ) (hv : InII v) (horth : form v weyl = 0)
    (h2 : form v v = 2) : False := by
  have hred : ∃ w : Fin 26 → ℚ, InII w ∧ form w weyl = 0 ∧ form w w = 2 ∧
      0 ≤ w (Fin.last 25) ∧ w (Fin.last 25) ≤ 35 := by
    let q : ℤ := ⌊v (Fin.last 25) / 70⌋
    let v' := v - (q : ℚ) • weyl
    have hv' : InII v' := inII_sub_zsmul_weyl hv q
    have ho' : form v' weyl = 0 := form_sub_weyl_orth horth q
    have h2' : form v' v' = 2 := by rw [form_sub_weyl_self horth q, h2]
    have hlo : 0 ≤ v' (Fin.last 25) := by
      simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weyl_last]
      have := Int.floor_le (v (Fin.last 25) / 70)
      linarith
    have hhi : v' (Fin.last 25) < 70 := by
      simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weyl_last]
      have := Int.lt_floor_add_one (v (Fin.last 25) / 70)
      linarith
    by_cases hle35 : v' (Fin.last 25) ≤ 35
    · exact ⟨v', hv', ho', h2', hlo, hle35⟩
    · let q2 : ℤ := 1
      let v'' := - (v' - (q2 : ℚ) • weyl)
      refine ⟨v'', inII_neg (inII_sub_zsmul_weyl hv' q2), ?_, ?_, ?_, ?_⟩
      · have h := form_sub_weyl_orth ho' q2
        simp only [v'', form, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h ⊢; linarith
      · have h := form_sub_weyl_self ho' q2
        rw [h2'] at h
        simp only [v'', form, Pi.neg_apply, neg_mul_neg] at h ⊢; linarith
      · simp only [v'', q2, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weyl_last,
          Int.cast_one, one_mul]; linarith
      · simp only [v'', q2, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weyl_last,
          Int.cast_one, one_mul]; linarith
  obtain ⟨w, hw, hw_orth, hw_2, hw_lo, hw_hi⟩ := hred
  have hu_ex : ∃ u : Fin 26 → ℤ, (∀ i, 2 * w i = u i) ∧ (∀ i, u i % 2 = u (Fin.last 25) % 2) := by
    rcases hw.1 with hint | hhalf
    · choose a ha using hint
      refine ⟨fun i => 2 * a i, fun i => by rw [ha i]; push_cast; ring, fun i => by dsimp only; omega⟩
    · choose a ha using hhalf
      refine ⟨fun i => 2 * a i + 1, fun i => by rw [ha i]; push_cast; ring, fun i => by dsimp only; omega⟩
  obtain ⟨u, hu, hpar⟩ := hu_ex
  have hs_lo : 0 ≤ u (Fin.last 25) := by
    have : (0 : ℚ) ≤ (u (Fin.last 25) : ℚ) := by rw [← hu]; linarith
    exact_mod_cast this
  have hs_hi : u (Fin.last 25) ≤ 70 := by
    have : (u (Fin.last 25) : ℚ) ≤ 70 := by rw [← hu]; linarith
    exact_mod_cast this
  set s : ℕ := (u (Fin.last 25)).toNat
  have hs_eq : (s : ℤ) = u (Fin.last 25) := Int.toNat_of_nonneg hs_lo
  have hs_eq_q : (s : ℚ) = (u (Fin.last 25) : ℚ) := by exact_mod_cast hs_eq
  have hs_le70 : s ≤ 70 := by omega
  have hsum_sq : ∑ i : Fin 25, (70 * u i.castSucc - (s : ℤ) * (i.1 : ℤ)) ^ 2 = 39200 := by
    have hq := form_weyl_sq_eq w hw_orth
    rw [hw_2] at hq
    have hcast : ((∑ i : Fin 25, (70 * u i.castSucc - (s : ℤ) * (i.1 : ℤ)) ^ 2 : ℤ) : ℚ) =
        4 * ∑ i : Fin 25, (70 * w i.castSucc - w (Fin.last 25) * (i.1 : ℚ)) ^ 2 := by
      push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs_eq_q, ← hu i.castSucc, ← hu (Fin.last 25)]
      have hl : (Fin.last 25 : Fin 26) = (25 : Fin 26) := rfl
      rw [hl]; ring
    have : ((∑ i : Fin 25, (70 * u i.castSucc - (s : ℤ) * (i.1 : ℤ)) ^ 2 : ℤ) : ℚ) = 39200 := by
      rw [hcast, hq]; norm_num
    exact_mod_cast this
  have hdot_eq : ∑ i : Fin 25, u i.castSucc * (i.1 : ℤ) = 70 * (s : ℤ) := by
    simp only [form, weyl_castSucc, weyl_last] at hw_orth
    have hcast : ((∑ i : Fin 25, u i.castSucc * (i.1 : ℤ) : ℤ) : ℚ) =
        ((70 * (s : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [hs_eq_q, ← hu (Fin.last 25)]
      have hl : ∑ i : Fin 25, (u i.castSucc : ℚ) * (i.1 : ℚ) =
          2 * ∑ i : Fin 25, w i.castSucc * (i.1 : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← hu i.castSucc]; ring
      rw [hl]; linarith
    exact_mod_cast hcast
  by_cases hs0 : s = 0
  · have hsum_u : ∑ i : Fin 25, u i.castSucc ^ 2 = 8 := by
      have : 4900 * ∑ i : Fin 25, u i.castSucc ^ 2 = 39200 := by
        rw [hs0] at hsum_sq
        rw [Finset.mul_sum]
        convert hsum_sq using 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      omega
    have hdot0 : ∑ i : Fin 25, u i.castSucc * (i.1 : ℤ) = 0 := by simpa [hs0] using hdot_eq
    have heven_u : ∀ i : Fin 25, 2 ∣ u i.castSucc := fun i => by
      have := hpar i.castSucc; rw [← hs_eq, hs0] at this; omega
    let a : Fin 25 → ℤ := fun i => u i.castSucc / 2
    have hau : ∀ i : Fin 25, u i.castSucc = 2 * a i := fun i => by
      have := heven_u i; dsimp [a]; omega
    have hsa : ∑ i : Fin 25, a i ^ 2 = 2 := by
      have : 4 * ∑ i : Fin 25, a i ^ 2 = 8 := by
        rw [Finset.mul_sum]
        convert hsum_u using 1
        exact Finset.sum_congr rfl fun i _ => by rw [hau i]; ring
      omega
    have hda : ∑ i : Fin 25, a i * (i.1 : ℤ) = 0 := by
      have : 2 * ∑ i : Fin 25, a i * (i.1 : ℤ) = 0 := by
        rw [Finset.mul_sum]
        convert hdot0 using 1
        exact Finset.sum_congr rfl fun i _ => by rw [hau i]; ring
      omega
    have ha_le1 : ∀ i : Fin 25, -1 ≤ a i ∧ a i ≤ 1 := fun i => by
      have h1 : a i ^ 2 ≤ ∑ j : Fin 25, a j ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      constructor <;> nlinarith
    have hne : ∀ i : Fin 25, a i = 0 ∨ a i = 1 ∨ a i = -1 := fun i => by
      have := ha_le1 i; omega
    have h2 : ∑ i : Fin 25, a i ^ 2 = ((Finset.univ.filter fun i : Fin 25 => a i ≠ 0).card : ℤ) := by
      calc ∑ i : Fin 25, a i ^ 2
          = ∑ i : Fin 25, if a i ≠ 0 then (1 : ℤ) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases hne i with h | h | h <;> simp [h]
        _ = ((Finset.univ.filter fun i : Fin 25 => a i ≠ 0).card : ℤ) := by
              rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin 25 => a i ≠ 0).card = 2 := by omega
    obtain ⟨i1, i2, hne12, hset⟩ := Finset.card_eq_two.mp hcard
    have hdot2 : a i1 * (i1.1 : ℤ) + a i2 * (i2.1 : ℤ) = 0 := by
      have : ∑ i : Fin 25, a i * (i.1 : ℤ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 25 => a i ≠ 0), a i * (i.1 : ℤ) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp at hi; simp [hi]
      rw [this, hset, Finset.sum_pair hne12] at hda
      exact hda
    have hi1_ne : a i1 ≠ 0 := by
      have : i1 ∈ Finset.univ.filter (fun i : Fin 25 => a i ≠ 0) := by rw [hset]; simp
      simpa using this
    have hi2_ne : a i2 ≠ 0 := by
      have : i2 ∈ Finset.univ.filter (fun i : Fin 25 => a i ≠ 0) := by rw [hset]; simp
      simpa using this
    have hval1 : a i1 = 1 ∨ a i1 = -1 := (hne i1).resolve_left hi1_ne
    have hval2 : a i2 = 1 ∨ a i2 = -1 := (hne i2).resolve_left hi2_ne
    have : i1.1 ≠ i2.1 := fun h => hne12 (Fin.ext h)
    rcases hval1 with h1 | h1 <;> rcases hval2 with h2' | h2' <;> rw [h1, h2'] at hdot2 <;> omega
  · by_cases hs2 : s = 2
    · have hsum_u : ∑ i : Fin 25, u i.castSucc ^ 2 = 12 := by
        have h1 : ∑ i : Fin 25, (70 * u i.castSucc - (2 : ℤ) * (i.1 : ℤ)) ^ 2 =
            4900 * (∑ i : Fin 25, u i.castSucc ^ 2) -
            280 * (∑ i : Fin 25, u i.castSucc * (i.1 : ℤ)) +
            4 * (∑ i : Fin 25, (i.1 : ℤ) ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hsq2 : ∑ i : Fin 25, (70 * u i.castSucc - (2 : ℤ) * (i.1 : ℤ)) ^ 2 = 39200 := by
          simpa [hs2] using hsum_sq
        have hdot2 : ∑ i : Fin 25, u i.castSucc * (i.1 : ℤ) = 140 := by
          have := hdot_eq; rw [hs2] at this; norm_num at this; exact this
        rw [h1, hdot2, sum_fin25_sq_int] at hsq2
        omega
      have heven_u : ∀ i : Fin 25, 2 ∣ u i.castSucc := fun i => by
        have := hpar i.castSucc; rw [← hs_eq, hs2] at this; omega
      let a : Fin 25 → ℤ := fun i => u i.castSucc / 2
      have hau : ∀ i : Fin 25, u i.castSucc = 2 * a i := fun i => by
        have := heven_u i; dsimp [a]; omega
      have hsa : ∑ i : Fin 25, a i ^ 2 = 3 := by
        have : 4 * ∑ i : Fin 25, a i ^ 2 = 12 := by
          rw [Finset.mul_sum]
          convert hsum_u using 1
          exact Finset.sum_congr rfl fun i _ => by rw [hau i]; ring
        omega
      have hda : ∑ i : Fin 25, a i * (i.1 : ℤ) = 70 := by
        have hdot2 : ∑ i : Fin 25, u i.castSucc * (i.1 : ℤ) = 140 := by
          have := hdot_eq; rw [hs2] at this; norm_num at this; exact this
        have : 2 * ∑ i : Fin 25, a i * (i.1 : ℤ) = 140 := by
          rw [Finset.mul_sum]
          convert hdot2 using 1
          exact Finset.sum_congr rfl fun i _ => by rw [hau i]; ring
        omega
      have hsq_le1 : ∀ i : Fin 25, a i ^ 2 ≤ 1 := fun i => by
        by_contra h
        have h4 : 4 ≤ a i ^ 2 := by
          have : a i ≥ 2 ∨ a i ≤ -2 := by
            by_contra hc; push Not at hc
            have : a i = -1 ∨ a i = 0 ∨ a i = 1 := by omega
            rcases this with hv | hv | hv <;> simp [hv] at h
          rcases this with hv | hv <;> nlinarith
        have := Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        omega
      have hle1 : ∀ i : Fin 25, a i ≤ 1 := fun i => by
        have := hsq_le1 i; nlinarith
      let S := Finset.univ.filter (fun i : Fin 25 => a i ≠ 0)
      have hcard_eq : (S.card : ℤ) = 3 := by
        calc (S.card : ℤ)
            = ∑ i : Fin 25, if a i ≠ 0 then (1 : ℤ) else 0 := (Finset.sum_boole _ _).symm
          _ = ∑ i : Fin 25, a i ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases h0 : a i = 0
                · simp [h0]
                · have hsq := hsq_le1 i
                  have hge1 : 1 ≤ a i ^ 2 := by
                    have : 1 ≤ a i ∨ a i ≤ -1 := by omega
                    rcases this with h | h <;> nlinarith
                  simp [h0, le_antisymm hsq hge1]
          _ = 3 := hsa
      have hcard3 : S.card = 3 := by exact_mod_cast hcard_eq
      have hbound : ∑ i : Fin 25, a i * (i.1 : ℤ) ≤ ∑ i ∈ S, (i.1 : ℤ) := by
        calc ∑ i : Fin 25, a i * (i.1 : ℤ)
            = ∑ i ∈ S, a i * (i.1 : ℤ) := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                simp [S] at hi; simp [hi]
          _ ≤ ∑ i ∈ S, (i.1 : ℤ) := Finset.sum_le_sum fun i _ => by
                have := hle1 i; nlinarith
      obtain ⟨x, y, z, hxy, hxz, hyz, hS_eq⟩ := Finset.card_eq_three.mp hcard3
      rw [hS_eq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hbound
      have h1 : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
      have h2 : x.1 ≠ z.1 := fun h => hxz (Fin.ext h)
      have h3 : y.1 ≠ z.1 := fun h => hyz (Fin.ext h)
      omega
    · have hle_min : minSumOf s ≤ ∑ i : Fin 25, (70 * u i.castSucc - (s : ℤ) * (i.1 : ℤ)) ^ 2 := by
        rw [minSumOf_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        have hp : u i.castSucc % 2 = (s : ℤ) % 2 := by rw [hs_eq]; exact hpar i.castSucc
        have := sq_diff_eq s i.1 (u i.castSucc) hp
        have := incOf_nonneg s i.1 ((u i.castSucc - kOf s i.1) / 2)
        omega
      have hs1_or : s = 1 ∨ 3 ≤ s := by omega
      rcases hs1_or with hs1 | hs3
      · have hmin1 : 39200 < minSumOf 1 := by decide
        rw [hs1] at hle_min hsum_sq; omega
      · rcases minSumOf_gt_or_small ⟨s, by omega⟩ hs3 with hgt | hs_case
        · dsimp only at hgt; omega
        · have hrem_lt : 39200 - minSumOf s < 39200 := by
            have := minSumOf_pos_of_ne_zero s (by omega) hs_le70
            omega
          have hmod : ∀ i : Fin 25, 25 - 25 ≤ i.1 → u i.castSucc % 2 = (s : ℤ) % 2 :=
            fun i _ => by rw [hs_eq]; exact hpar i.castSucc
          have hfilt_univ : Finset.univ.filter (fun i : Fin 25 => 25 - 25 ≤ i.1) = Finset.univ := by
            ext i; simp
          have hrem_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin 25 => 25 - 25 ≤ i.1),
              ((70 * u i.castSucc - (s : ℤ) * (i.1 : ℤ)) ^ 2 - (resOf s i.1) ^ 2) =
              39200 - minSumOf s := by
            rw [hfilt_univ, Finset.sum_sub_distrib, hsum_sq, minSumOf_eq]
          have hdot_neg : ∑ i ∈ Finset.univ.filter (fun i : Fin 25 => 25 - 25 ≤ i.1),
              ((u i.castSucc - kOf s i.1) / 2 * (i.1 : ℤ)) = -(dotKOf s / 2) := by
            rw [hfilt_univ]
            have h2 : 2 * ∑ i : Fin 25, ((u i.castSucc - kOf s i.1) / 2 * (i.1 : ℤ)) =
                -dotKOf s := by
              rw [Finset.mul_sum]
              have hl : ∑ i : Fin 25, 2 * ((u i.castSucc - kOf s i.1) / 2 * (i.1 : ℤ)) =
                  ∑ i : Fin 25, (u i.castSucc - kOf s i.1) * (i.1 : ℤ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hp := hmod i (by omega)
                have hk := kOf_mod s i.1
                have hu_eq : 2 * ((u i.castSucc - kOf s i.1) / 2) = u i.castSucc - kOf s i.1 := by omega
                rw [← mul_assoc, hu_eq]
              rw [hl]
              simp only [sub_mul, Finset.sum_sub_distrib, hdot_eq, dotKOf_eq]
              ring
            omega
          have htrue : checkS s = true :=
            canSolveFrom_complete s 25 (39200 - minSumOf s) (dotKOf s / 2) (fun i => u i.castSucc)
              le_rfl hrem_lt hmod hrem_eq hdot_neg
          have hfalse : checkS s = false := by
            dsimp only at hs_case
            rcases hs_case with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              rw [h]
            · exact checkS_5
            · exact checkS_6
            · exact checkS_8
            · exact checkS_12
            · exact checkS_14
            · exact checkS_18
            · exact checkS_20
            · exact checkS_24
            · exact checkS_28
            · exact checkS_30
            · exact checkS_36
            · exact checkS_40
            · exact checkS_42
            · exact checkS_46
            · exact checkS_56
            · exact checkS_60
            · exact checkS_68
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse

private lemma int_mul_weyl_of_zero (v : Fin 26 → ℚ) (hv : InII v) (horth : form v weyl = 0)
    (h0 : form v v = 0) : ∃ n : ℤ, v = (n : ℚ) • weyl := by
  have h := form_weyl_sq_eq v horth
  rw [h0, mul_zero] at h
  have hzero : ∀ i : Fin 25, 70 * v i.castSucc - v (Fin.last 25) * (i.1 : ℚ) = 0 := fun i =>
    eq_zero_of_pow_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i))
  have hvlast : v (Fin.last 25) = 70 * v (Fin.castSucc ⟨1, by omega⟩) := by
    have := hzero ⟨1, by omega⟩; change 70 * v (Fin.castSucc ⟨1, by omega⟩) - v (Fin.last 25) * 1 = 0 at this; linarith
  have hv0 : v (Fin.castSucc ⟨0, by omega⟩) = 0 := by
    have := hzero ⟨0, by omega⟩; change 70 * v (Fin.castSucc ⟨0, by omega⟩) - v (Fin.last 25) * 0 = 0 at this; linarith
  have hc_int : ∃ n : ℤ, v (Fin.castSucc ⟨1, by omega⟩) = n := by
    rcases hv.1 with hint | hhalf
    · exact hint _
    · obtain ⟨m, hm⟩ := hhalf (Fin.castSucc ⟨0, by omega⟩)
      rw [hv0] at hm
      have : (2 * m + 1 : ℤ) = 0 := by
        have : ((2 * m + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
        exact_mod_cast this
      omega
  obtain ⟨n, hn⟩ := hc_int
  refine ⟨n, funext fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · simp only [Pi.smul_apply, smul_eq_mul, weyl_last, hvlast, hn]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, weyl_castSucc]
    have hj := hzero j; rw [hvlast, hn] at hj; linarith

theorem solution :
    (InII weyl ∧ form weyl weyl = 0) ∧
    (∀ v, InII v → ∃ k : ℤ, form v v = 2 * k) ∧
    (∀ v, form v weyl = 0 → 0 ≤ form v v) ∧
    (∀ v, InII v → form v weyl = 0 → form v v = 0 → ∃ n : ℤ, v = (n : ℚ) • weyl) ∧
    (∀ v, InII v → form v weyl = 0 → (∀ n : ℤ, v ≠ (n : ℚ) • weyl) → 4 ≤ form v v) ∧
    (∃ v, InII v ∧ form v weyl = 0 ∧ form v v = 4) ∧
    (∀ v, InII v → form v weyl = 0 → (∃ n : ℤ, v - (-v) = (n : ℚ) • weyl) → ∃ n : ℤ, v = (n : ℚ) • weyl) := by
  refine ⟨⟨inII_weyl, form_weyl_weyl⟩, inII_even, ?_, int_mul_weyl_of_zero, ?_, ?_, ?_⟩
  · intro v horth
    have h := form_weyl_sq_eq v horth
    have hnn : (0 : ℚ) ≤ ∑ i : Fin 25, (70 * v i.castSucc - v (Fin.last 25) * (i.1 : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · intro v hv horth hne
    obtain ⟨k, hk⟩ := inII_even v hv
    have hnn : 0 ≤ form v v := by
      have h := form_weyl_sq_eq v horth
      have hsn : (0 : ℚ) ≤ ∑ i : Fin 25, (70 * v i.castSucc - v (Fin.last 25) * (i.1 : ℚ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hk0 : 0 ≤ k := by
      have : (0 : ℚ) ≤ (2 * k : ℤ) := by push_cast; linarith
      have : 0 ≤ (2 * k : ℤ) := by exact_mod_cast this
      omega
    have hk_ne0 : k ≠ 0 := fun hkz => by
      obtain ⟨n, hn⟩ := int_mul_weyl_of_zero v hv horth (by rw [hk, hkz]; norm_num)
      exact hne n hn
    have hk_ne1 : k ≠ 1 := fun hk1 =>
      no_norm_two v hv horth (by rw [hk, hk1]; norm_num)
    have hk2 : (2 : ℤ) ≤ k := by omega
    have hk2_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    linarith
  · refine ⟨fun i => if i = 0 then 2 else 0, ?_, ?_, ?_⟩
    · refine ⟨Or.inl fun i => ?_, 1, ?_⟩
      · by_cases h : i = 0
        · exact ⟨2, by simp [h]⟩
        · exact ⟨0, by simp [h]⟩
      · simp [Finset.sum_ite_eq']
    · simp [form, weyl_castSucc, Finset.sum_ite_eq']
    · simp [form, Finset.sum_ite_eq']; norm_num
  · intro v hv _ ⟨n, hn⟩
    have hv0 : v (Fin.castSucc ⟨0, by omega⟩) = 0 := by
      have := congrFun hn (Fin.castSucc ⟨0, by omega⟩)
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, weyl_castSucc] at this
      change v (Fin.castSucc ⟨0, by omega⟩) - -v (Fin.castSucc ⟨0, by omega⟩) = (n : ℚ) * 0 at this
      linarith
    have hv1 : v (Fin.castSucc ⟨1, by omega⟩) = (n : ℚ) / 2 := by
      have := congrFun hn (Fin.castSucc ⟨1, by omega⟩)
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, weyl_castSucc] at this
      change v (Fin.castSucc ⟨1, by omega⟩) - -v (Fin.castSucc ⟨1, by omega⟩) = (n : ℚ) * 1 at this
      linarith
    have hc_int : ∃ m : ℤ, v (Fin.castSucc ⟨1, by omega⟩) = m := by
      rcases hv.1 with hint | hhalf
      · exact hint _
      · obtain ⟨k, hk⟩ := hhalf (Fin.castSucc ⟨0, by omega⟩)
        rw [hv0] at hk
        have : (2 * k + 1 : ℤ) = 0 := by
          have : ((2 * k + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
          exact_mod_cast this
        omega
    obtain ⟨m, hm⟩ := hc_int
    have hnm : n = 2 * m := by
      have : ((n : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨m, funext fun i => ?_⟩
    have hi := congrFun hn i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hnm, Int.cast_mul,
      Int.cast_ofNat] at hi ⊢
    linarith

end OMA.S_mo_88873.Proof

theorem OMA.solution : type_of% @OMA.S_mo_88873.main :=
  OMA.S_mo_88873.Proof.solution
