import OMAStatements.S_mo_261993
import Mathlib

open OMA.S_mo_261993

private lemma isStochastic_pow {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochastic P) : ∀ t : ℕ, IsStochastic (P ^ t)
  | 0 => ⟨fun x y => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
          fun x => by simp [Matrix.one_apply]⟩
  | t + 1 => by
    obtain ⟨hnn, hsum⟩ := isStochastic_pow hP t
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hP.1 x z) (hnn z y)
    · rw [pow_succ']
      calc ∑ y, (P * P ^ t) x y = ∑ y, ∑ z, P x z * (P ^ t) z y := by
            simp [Matrix.mul_apply]
        _ = ∑ z, ∑ y, P x z * (P ^ t) z y := Finset.sum_comm
        _ = ∑ z, P x z * ∑ y, (P ^ t) z y := by
            refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ z, P x z * 1 := by simp [hsum]
        _ = 1 := by simp [hP.2 x]

private lemma reach_nonneg {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochastic P) (t : ℕ) (x : Ω) (L : Finset Ω) :
    0 ≤ reach P t x L :=
  Finset.sum_nonneg fun y _ => (isStochastic_pow hP t).1 x y

private lemma reach_le_one {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochastic P) (t : ℕ) (x : Ω) (L : Finset Ω) :
    reach P t x L ≤ 1 := by
  have hs := isStochastic_pow hP t
  calc ∑ y ∈ L, (P ^ t) x y ≤ ∑ y, (P ^ t) x y :=
        Finset.sum_le_univ_sum_of_nonneg (hs.1 x)
    _ = 1 := hs.2 x

private lemma reach_succ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (t : ℕ) (x : Ω) (L : Finset Ω) :
    reach P (t + 1) x L = ∑ z, P x z * reach P t z L := by
  unfold reach
  rw [pow_succ']
  calc ∑ y ∈ L, (P * P ^ t) x y = ∑ y ∈ L, ∑ z, P x z * (P ^ t) z y := by
        simp [Matrix.mul_apply]
    _ = ∑ z, ∑ y ∈ L, P x z * (P ^ t) z y := Finset.sum_comm
    _ = ∑ z, P x z * ∑ y ∈ L, (P ^ t) z y :=
        Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

private lemma reach_add {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (s t : ℕ) (x : Ω) (L : Finset Ω) :
    reach P (s + t) x L = ∑ z, (P ^ s) x z * reach P t z L := by
  unfold reach
  rw [pow_add]
  calc ∑ y ∈ L, (P ^ s * P ^ t) x y = ∑ y ∈ L, ∑ z, (P ^ s) x z * (P ^ t) z y := by
        simp [Matrix.mul_apply]
    _ = ∑ z, ∑ y ∈ L, (P ^ s) x z * (P ^ t) z y := Finset.sum_comm
    _ = ∑ z, (P ^ s) x z * ∑ y ∈ L, (P ^ t) z y :=
        Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

private lemma stay_lower {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochastic P) {S : Finset Ω} {e : ℝ} (he : 0 ≤ e)
    (hstay : ∀ x ∈ S, 1 - e ≤ ∑ y ∈ S, P x y) :
    ∀ (t : ℕ), ∀ x ∈ S, 1 - (t : ℝ) * e ≤ reach P t x S
  | 0, x, hx => by
    simp [reach, Matrix.one_apply, hx]
  | t + 1, x, hx => by
    by_cases hneg : 1 - (t : ℝ) * e < 0
    · have : 1 - ((t + 1 : ℕ) : ℝ) * e ≤ 0 := by push_cast; linarith
      exact this.trans (reach_nonneg hP (t + 1) x S)
    · push Not at hneg
      rw [reach_succ]
      calc 1 - ((t + 1 : ℕ) : ℝ) * e ≤ (1 - e) * (1 - (t : ℝ) * e) := by
            push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg t) (sq_nonneg e)]
        _ ≤ (∑ z ∈ S, P x z) * (1 - (t : ℝ) * e) :=
            mul_le_mul_of_nonneg_right (hstay x hx) hneg
        _ = ∑ z ∈ S, P x z * (1 - (t : ℝ) * e) := Finset.sum_mul _ _ _
        _ ≤ ∑ z ∈ S, P x z * reach P t z S :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (stay_lower hP he hstay t z hz) (hP.1 x z)
        _ ≤ ∑ z, P x z * reach P t z S :=
            Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hP.1 x z) (reach_nonneg hP t z S)

private lemma stage_lower {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochastic P) {S0 S1 : Finset Ω} {p e : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hsub : S1 ⊆ S0)
    (hadv : ∀ x ∈ S0, p ≤ ∑ y ∈ S1, P x y)
    (hlong0 : ∀ x ∈ S0, 1 - e ≤ ∑ y ∈ S0, P x y)
    (hlong1 : ∀ x ∈ S1, 1 - e ≤ ∑ y ∈ S1, P x y) :
    ∀ (m : ℕ), ∀ x ∈ S0, 1 - (1 - p) ^ m - (m : ℝ) * e ≤ reach P m x S1
  | 0, x, _ => by
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]
    exact reach_nonneg hP 0 x S1
  | m + 1, x, hx => by
    by_cases hneg : 1 - (m : ℝ) * e < 0
    · have hpow_nn : 0 ≤ (1 - p) ^ (m + 1) := pow_nonneg (by linarith) _
      have : 1 - (1 - p) ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * e ≤ 0 := by push_cast; linarith
      exact this.trans (reach_nonneg hP (m + 1) x S1)
    · push Not at hneg
      rw [reach_succ]
      let a := ∑ z ∈ S1, P x z
      let b := ∑ z ∈ S0 \ S1, P x z
      have hab_eq : a + b = ∑ z ∈ S0, P x z := by
        dsimp only [a, b]; rw [add_comm, Finset.sum_sdiff hsub]
      have ha_ge : p ≤ a := hadv x hx
      have hab_ge : 1 - e ≤ a + b := hab_eq ▸ hlong0 x hx
      have hab_le : a + b ≤ 1 := hab_eq ▸ (Finset.sum_le_univ_sum_of_nonneg (hP.1 x)).trans_eq (hP.2 x)
      have hb_le : b ≤ 1 - p := by linarith
      have hpow_nn : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
      have hsplit : ∑ z ∈ S1, P x z * reach P m z S1 + ∑ z ∈ S0 \ S1, P x z * reach P m z S1 ≤
          ∑ z, P x z * reach P m z S1 := by
        rw [add_comm, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
        exact Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hP.1 x z) (reach_nonneg hP m z S1)
      have h1 : a * (1 - (m : ℝ) * e) ≤ ∑ z ∈ S1, P x z * reach P m z S1 := by
        dsimp only [a]; rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (stay_lower hP he hlong1 m z hz) (hP.1 x z)
      have h2 : b * (1 - (1 - p) ^ m - (m : ℝ) * e) ≤ ∑ z ∈ S0 \ S1, P x z * reach P m z S1 := by
        dsimp only [b]; rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left
            (stage_lower hP hp0 hp1 he hsub hadv hlong0 hlong1 m z (Finset.mem_sdiff.mp hz).1)
            (hP.1 x z)
      have hcalc : 1 - (1 - p) ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * e ≤
          a * (1 - (m : ℝ) * e) + b * (1 - (1 - p) ^ m - (m : ℝ) * e) := by
        have hstep1 : (1 - e) * (1 - (m : ℝ) * e) ≤ (a + b) * (1 - (m : ℝ) * e) :=
          mul_le_mul_of_nonneg_right hab_ge hneg
        have hstep2 : b * (1 - p) ^ m ≤ (1 - p) * (1 - p) ^ m :=
          mul_le_mul_of_nonneg_right hb_le hpow_nn
        have hstep3 : 1 - ((m + 1 : ℕ) : ℝ) * e ≤ (1 - e) * (1 - (m : ℝ) * e) := by
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg e)]
        have hpow_succ : (1 - p) * (1 - p) ^ m = (1 - p) ^ (m + 1) := (pow_succ' _ _).symm
        linarith
      linarith

private lemma weights_sum (n : ℕ) (p : ℝ) :
    ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) = 1 := by
  have hprod : (∏ _i : Fin n, (p + (1 - p))) =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ _i ∈ R, p) * ∏ _i ∈ Finset.univ \ R, (1 - p) :=
    Finset.prod_add (fun _ => p) (fun _ => 1 - p) Finset.univ
  have hlhs : (∏ _i : Fin n, (p + (1 - p))) = 1 := by simp
  rw [hlhs, show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext R; simp] at hprod
  conv_rhs => rw [hprod]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ R),
    Finset.card_univ, Fintype.card_fin]

private lemma weights_notMem_sum (n : ℕ) (p : ℝ) (i : Fin n) :
    ∑ R ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun R => i ∉ R),
      p ^ R.card * (1 - p) ^ (n - R.card) = 1 - p := by
  let S : Finset (Fin n) := Finset.univ.erase i
  have hcardS : S.card = n - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hprod : (∏ _j ∈ S, (p + (1 - p))) =
      ∑ R ∈ S.powerset, (∏ _j ∈ R, p) * ∏ _j ∈ S \ R, (1 - p) :=
    Finset.prod_add (fun _ => p) (fun _ => 1 - p) S
  have hlhs : (∏ _j ∈ S, (p + (1 - p))) = 1 := by simp
  rw [hlhs] at hprod
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun R => i ∉ R) = S.powerset := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, S,
      Finset.subset_iff, Finset.mem_erase, and_true]
    exact ⟨fun hi j hj => fun e => hi (e ▸ hj), fun h hi => h hi rfl⟩
  rw [hfilt]
  have hrew : ∑ R ∈ S.powerset, p ^ R.card * (1 - p) ^ (n - R.card) =
      (1 - p) * ∑ R ∈ S.powerset, p ^ R.card * (1 - p) ^ (S.card - R.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hle : R.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
    have hn_pos : 1 ≤ n := Fin.pos i
    have hexp : n - R.card = (S.card - R.card) + 1 := by omega
    rw [hexp, pow_succ']; ring
  rw [hrew, show ∑ R ∈ S.powerset, p ^ R.card * (1 - p) ^ (S.card - R.card) = 1 by
    conv_rhs => rw [hprod]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR)]]
  ring

private lemma parts_stochastic (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (keep : Prop) [Decidable keep] : IsStochastic (parts n p keep) := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · unfold parts
    refine Finset.sum_nonneg fun R _ => ?_
    refine mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)) ?_
    split_ifs <;> norm_num
  · unfold parts
    rw [Finset.sum_comm]
    calc ∑ R : Finset (Fin n), ∑ Y : Finset (Fin n),
            p ^ R.card * (1 - p) ^ (n - R.card) *
              (if (if X = Finset.univ ∨ keep then X ∪ R else R) = Y then 1 else 0)
        = ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
            ∑ Y : Finset (Fin n), (if (if X = Finset.univ ∨ keep then X ∪ R else R) = Y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun R _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) := by
          refine Finset.sum_congr rfl fun R _ => by simp
      _ = 1 := weights_sum n p

private lemma parts_true_reach_lower (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (T : ℕ) (X : Finset (Fin n)),
      1 - ((Finset.univ \ X).card : ℝ) * (1 - p) ^ T ≤
        reach (parts n p True) T X {Finset.univ}
  | 0, X => by
    by_cases hX : X = Finset.univ
    · subst hX; simp [reach, Matrix.one_apply]
    · have hne : (Finset.univ \ X).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        exact hX (Finset.eq_univ_of_forall fun i => he (Finset.mem_univ i))
      have hc : (1 : ℝ) ≤ ((Finset.univ \ X).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr hne
      have : 1 - ((Finset.univ \ X).card : ℝ) * (1 - p) ^ 0 ≤ 0 := by rw [pow_zero, mul_one]; linarith
      exact this.trans (reach_nonneg (parts_stochastic n p hp0 hp1 True) 0 X {Finset.univ})
  | T + 1, X => by
    rw [reach_succ]
    have hstep : ∑ Z : Finset (Fin n), parts n p True X Z * reach (parts n p True) T Z {Finset.univ} =
        ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
          reach (parts n p True) T (X ∪ R) {Finset.univ} := by
      unfold parts
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp
    rw [hstep]
    have hge : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
          (1 - ((Finset.univ \ (X ∪ R)).card : ℝ) * (1 - p) ^ T) ≤
        ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
          reach (parts n p True) T (X ∪ R) {Finset.univ} :=
      Finset.sum_le_sum fun R _ =>
        mul_le_mul_of_nonneg_left (parts_true_reach_lower n p hp0 hp1 T (X ∪ R))
          (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
    have hcalc : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
          (1 - ((Finset.univ \ (X ∪ R)).card : ℝ) * (1 - p) ^ T) =
        1 - ((Finset.univ \ X).card : ℝ) * (1 - p) ^ (T + 1) := by
      have hsub_sum : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
            ((Finset.univ \ (X ∪ R)).card : ℝ) =
          ((Finset.univ \ X).card : ℝ) * (1 - p) := by
        have hcard : ∀ R : Finset (Fin n),
            ((Finset.univ \ (X ∪ R)).card : ℝ) =
              ∑ i ∈ Finset.univ \ X, if i ∉ R then (1 : ℝ) else 0 := fun R => by
          rw [Finset.sum_boole, show (Finset.univ \ X).filter (fun i => i ∉ R) =
            Finset.univ \ (X ∪ R) by ext i; simp [not_or]]
        simp_rw [hcard, Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ i ∈ Finset.univ \ X, ∑ R : Finset (Fin n),
                p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∉ R then 1 else 0)
            = ∑ i ∈ Finset.univ \ X, ∑ R ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun R => i ∉ R),
                p ^ R.card * (1 - p) ^ (n - R.card) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
          _ = ∑ _i ∈ Finset.univ \ X, (1 - p) :=
              Finset.sum_congr rfl fun i _ => weights_notMem_sum n p i
          _ = ((Finset.univ \ X).card : ℝ) * (1 - p) := by simp; ring
      calc ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
              (1 - ((Finset.univ \ (X ∪ R)).card : ℝ) * (1 - p) ^ T)
          = (∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card)) -
              (∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
                ((Finset.univ \ (X ∪ R)).card : ℝ)) * (1 - p) ^ T := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun R _ => by ring
        _ = 1 - ((Finset.univ \ X).card : ℝ) * (1 - p) * (1 - p) ^ T := by
            rw [weights_sum n p, hsub_sum]
        _ = 1 - ((Finset.univ \ X).card : ℝ) * (1 - p) ^ (T + 1) := by ring
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_261993.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Robust ladder lower bound
    intro Ω _ _ P hP n S p e hp0 hp1 he hlad m A hA
    have hchain : ∀ k ≤ n, (1 - (1 - p) ^ m) ^ k - ((k * m : ℕ) : ℝ) * e ≤
        reach P (k * m) A (S k) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [reach, Matrix.one_apply, hA]
      | succ k ih =>
        intro hk
        have hkm := ih (Nat.le_of_succ_le hk)
        rw [Nat.succ_mul]
        rw [reach_add]
        let α : ℝ := 1 - (1 - p) ^ m
        have hα0 : 0 ≤ α := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
        have hα1 : α ≤ 1 := sub_le_self 1 (pow_nonneg (by linarith) _)
        by_cases hneg : α - (m : ℝ) * e < 0
        · have hαk : α ^ k ≤ 1 := pow_le_one₀ hα0 hα1
          have h1 : α ^ (k + 1) ≤ α := by
            rw [pow_succ]; exact mul_le_of_le_one_left hα0 hαk
          have h2 : α ^ (k + 1) - ((k * m + m : ℕ) : ℝ) * e ≤ 0 := by
            push_cast
            have : 0 ≤ (k : ℝ) * (m : ℝ) * e := by positivity
            linarith
          exact h2.trans (Finset.sum_nonneg fun z _ =>
            mul_nonneg ((isStochastic_pow hP (k * m)).1 A z) (reach_nonneg hP m z (S (k + 1))))
        · push Not at hneg
          have hst := fun z hz => stage_lower hP hp0 hp1 he (hlad.decreasing k hk)
            (hlad.advance k hk) (hlad.longevity k (Nat.le_of_succ_le hk))
            (hlad.longevity (k + 1) hk) m z hz
          have hsum_ge : reach P (k * m) A (S k) * (α - (m : ℝ) * e) ≤
              ∑ z, (P ^ (k * m)) A z * reach P m z (S (k + 1)) := by
            unfold reach; rw [Finset.sum_mul]
            calc ∑ z ∈ S k, (P ^ (k * m)) A z * (α - (m : ℝ) * e)
                ≤ ∑ z ∈ S k, (P ^ (k * m)) A z * reach P m z (S (k + 1)) :=
                  Finset.sum_le_sum fun z hz =>
                    mul_le_mul_of_nonneg_left (hst z hz) ((isStochastic_pow hP (k * m)).1 A z)
              _ ≤ ∑ z, (P ^ (k * m)) A z * reach P m z (S (k + 1)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun z =>
                    mul_nonneg ((isStochastic_pow hP (k * m)).1 A z) (reach_nonneg hP m z (S (k + 1)))
          have hcalc : α ^ (k + 1) - ((k * m + m : ℕ) : ℝ) * e ≤
              (α ^ k - ((k * m : ℕ) : ℝ) * e) * (α - (m : ℝ) * e) := by
            have hαk : α ^ k ≤ 1 := pow_le_one₀ hα0 hα1
            have hme0 : 0 ≤ (m : ℝ) * e := by positivity
            have hkme0 : 0 ≤ ((k * m : ℕ) : ℝ) * e := by positivity
            rw [pow_succ]
            push_cast at hkme0 ⊢
            nlinarith
          have hmul : (α ^ k - ((k * m : ℕ) : ℝ) * e) * (α - (m : ℝ) * e) ≤
              reach P (k * m) A (S k) * (α - (m : ℝ) * e) :=
            mul_le_mul_of_nonneg_right hkm hneg
          exact (hcalc.trans hmul).trans hsum_ge
    exact hchain n le_rfl
  · -- (2) Direct transformation upper bound
    intro Ω _ _ P hP L q hq hstep T
    induction T with
    | zero =>
      intro A hA
      simp only [reach, pow_zero, Matrix.one_apply, Nat.cast_zero, zero_mul]
      rw [Finset.sum_eq_zero]
      intro y hy
      rw [if_neg (by rintro rfl; exact hA hy)]
    | succ T ih =>
      intro A hA
      rw [reach_succ]
      have hsplit : ∑ z, P A z * reach P T z L =
          ∑ z ∈ L, P A z * reach P T z L + ∑ z ∈ Finset.univ \ L, P A z * reach P T z L := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ L)]
      rw [hsplit]
      have h1 : ∑ z ∈ L, P A z * reach P T z L ≤ q := by
        calc ∑ z ∈ L, P A z * reach P T z L ≤ ∑ z ∈ L, P A z * 1 :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (reach_le_one hP T z L) (hP.1 A z)
          _ = ∑ z ∈ L, P A z := by simp
          _ ≤ q := hstep A hA
      have h2 : ∑ z ∈ Finset.univ \ L, P A z * reach P T z L ≤ (T : ℝ) * q := by
        calc ∑ z ∈ Finset.univ \ L, P A z * reach P T z L
            ≤ ∑ z ∈ Finset.univ \ L, P A z * ((T : ℝ) * q) :=
              Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left (ih z (Finset.mem_sdiff.mp hz).2) (hP.1 A z)
          _ = (∑ z ∈ Finset.univ \ L, P A z) * ((T : ℝ) * q) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((T : ℝ) * q) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_univ_sum_of_nonneg (hP.1 A)).trans_eq (hP.2 A)
          _ = (T : ℝ) * q := one_mul _
      push_cast; linarith
  · -- (3) Separation for supply of parts
    intro n hn d hd
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let C : ℝ := (n : ℝ) / d
    have hC_pos : 0 < C := div_pos hn_pos hd
    let p : ℝ := min 1 (d / (C + 1))
    have hp_pos : 0 < p := lt_min one_pos (div_pos hd (by linarith))
    have hp_le1 : p ≤ 1 := min_le_left _ _
    have hp_le_d : p ≤ d / (C + 1) := min_le_right _ _
    have hST := parts_stochastic n p (le_of_lt hp_pos) hp_le1 True
    have hSF := parts_stochastic n p (le_of_lt hp_pos) hp_le1 False
    let T : ℕ := ⌈C / p⌉₊
    refine ⟨p, hp_pos, hp_le1, hST, hSF, T, ?_, ?_⟩
    · -- Lower bound for keep = True
      have hlow := parts_true_reach_lower n p (le_of_lt hp_pos) hp_le1 T ∅
      rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin] at hlow
      have hTp : C ≤ (T : ℝ) * p := by
        have := Nat.le_ceil (C / p)
        exact (div_le_iff₀ hp_pos).mp this
      have hpow_exp : (1 - p) ^ T ≤ Real.exp (-((T : ℝ) * p)) := by
        calc (1 - p) ^ T ≤ (Real.exp (-p)) ^ T :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) T
          _ = Real.exp ((T : ℝ) * (-p)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-((T : ℝ) * p)) := by ring_nf
      have hexp_le : (n : ℝ) * Real.exp (-((T : ℝ) * p)) ≤ d := by
        have h1 : C ≤ Real.exp ((T : ℝ) * p) :=
          le_trans (by linarith : C ≤ (T : ℝ) * p + 1) (Real.add_one_le_exp _)
        have h2 : Real.exp (-((T : ℝ) * p)) ≤ C⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hC_pos h1
        calc (n : ℝ) * Real.exp (-((T : ℝ) * p)) ≤ (n : ℝ) * C⁻¹ :=
              mul_le_mul_of_nonneg_left h2 (le_of_lt hn_pos)
          _ = d := by dsimp only [C]; field_simp [ne_of_gt hd, ne_of_gt hn_pos]
      have hprod_le : (n : ℝ) * (1 - p) ^ T ≤ d :=
        (mul_le_mul_of_nonneg_left hpow_exp (le_of_lt hn_pos)).trans hexp_le
      linarith
    · -- Upper bound for keep = False
      have hstepF : ∀ X ∉ ({Finset.univ} : Finset (Finset (Fin n))),
          ∑ Y ∈ ({Finset.univ} : Finset (Finset (Fin n))), parts n p False X Y ≤ p ^ n := by
        intro X hX
        simp only [Finset.mem_singleton] at hX
        rw [Finset.sum_singleton]
        unfold parts
        have hcond : ¬ (X = Finset.univ ∨ False) := by simp [hX]
        simp only [hcond, ite_false]
        rw [Finset.sum_eq_single Finset.univ]
        · simp
        · intro R _ hR; simp [hR]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hup_gen : ∀ (T' : ℕ) (X : Finset (Fin n)), X ∉ ({Finset.univ} : Finset (Finset (Fin n))) →
          reach (parts n p False) T' X {Finset.univ} ≤ (T' : ℝ) * p ^ n := by
        intro T'
        induction T' with
        | zero =>
          intro X hX
          simp only [reach, pow_zero, Matrix.one_apply, Nat.cast_zero, zero_mul, Finset.sum_singleton]
          rw [if_neg (fun e => hX (Finset.mem_singleton.mpr e))]
        | succ T' ih =>
          intro X hX
          rw [reach_succ]
          have hsplit : ∑ Z, parts n p False X Z * reach (parts n p False) T' Z {Finset.univ} =
              parts n p False X Finset.univ * reach (parts n p False) T' Finset.univ {Finset.univ} +
              ∑ Z ∈ Finset.univ \ {Finset.univ},
                parts n p False X Z * reach (parts n p False) T' Z {Finset.univ} := by
            rw [← Finset.sum_singleton (f := fun Z => parts n p False X Z * reach (parts n p False) T' Z {Finset.univ}),
              ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          rw [hsplit]
          have h1 : parts n p False X Finset.univ * reach (parts n p False) T' Finset.univ {Finset.univ} ≤ p ^ n := by
            calc parts n p False X Finset.univ * reach (parts n p False) T' Finset.univ {Finset.univ}
                ≤ parts n p False X Finset.univ * 1 :=
                  mul_le_mul_of_nonneg_left (reach_le_one hSF T' _ _) (hSF.1 X _)
              _ = ∑ Y ∈ ({Finset.univ} : Finset (Finset (Fin n))), parts n p False X Y := by simp
              _ ≤ p ^ n := hstepF X hX
          have h2 : ∑ Z ∈ Finset.univ \ {Finset.univ},
                parts n p False X Z * reach (parts n p False) T' Z {Finset.univ} ≤ (T' : ℝ) * p ^ n := by
            calc ∑ Z ∈ Finset.univ \ {Finset.univ},
                    parts n p False X Z * reach (parts n p False) T' Z {Finset.univ}
                ≤ ∑ Z ∈ Finset.univ \ {Finset.univ}, parts n p False X Z * ((T' : ℝ) * p ^ n) :=
                  Finset.sum_le_sum fun Z hZ =>
                    mul_le_mul_of_nonneg_left (ih Z (Finset.mem_sdiff.mp hZ).2) (hSF.1 X Z)
              _ = (∑ Z ∈ Finset.univ \ {Finset.univ}, parts n p False X Z) * ((T' : ℝ) * p ^ n) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * ((T' : ℝ) * p ^ n) :=
                  mul_le_mul_of_nonneg_right
                    ((Finset.sum_le_univ_sum_of_nonneg (hSF.1 X)).trans_eq (hSF.2 X)) (by positivity)
              _ = (T' : ℝ) * p ^ n := one_mul _
          push_cast; linarith
      have hup : reach (parts n p False) T ∅ {Finset.univ} ≤ (T : ℝ) * p ^ n :=
        hup_gen T ∅ (by
          simp only [Finset.mem_singleton]
          intro h
          have := congrArg Finset.card h; simp at this; omega)
      have hT_le : (T : ℝ) ≤ C / p + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (le_of_lt (div_pos hC_pos hp_pos)))
      have hpn_le : p ^ (n - 1) ≤ p := by
        calc p ^ (n - 1) ≤ p ^ 1 := pow_le_pow_of_le_one (le_of_lt hp_pos) hp_le1 (by omega)
          _ = p := pow_one p
      have hbound : (T : ℝ) * p ^ n ≤ d := by
        have hTp : (T : ℝ) * p ≤ C + p := by
          have := mul_le_mul_of_nonneg_right hT_le (le_of_lt hp_pos)
          have hcancel : (C / p + 1) * p = C + p := by field_simp [ne_of_gt hp_pos]
          linarith
        calc (T : ℝ) * p ^ n = ((T : ℝ) * p) * p ^ (n - 1) := by
              rw [mul_assoc, ← pow_succ', show (n - 1) + 1 = n by omega]
          _ ≤ (C + 1) * p :=
              mul_le_mul (by linarith) hpn_le (pow_nonneg (le_of_lt hp_pos) _) (by linarith)
          _ ≤ (C + 1) * (d / (C + 1)) :=
              mul_le_mul_of_nonneg_left hp_le_d (by linarith)
          _ = d := by field_simp [show (C + 1) ≠ 0 by linarith]
      linarith
