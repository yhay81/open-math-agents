import OMAStatements.S_mo_227647
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_227647

private lemma hasSum_int_pos_inv_sq :
    HasSum (fun k : ℤ => if 0 < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) (Real.pi ^ 2 / 6) := by
  have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun _ _ h => Int.ofNat.inj h
  rw [← hinj.hasSum_iff]
  · convert hasSum_zeta_two using 1
    funext n
    cases n with
    | zero => simp
    | succ m => simp
  · intro k hk
    have hle : ¬ (0 < k) := fun hpos => hk ⟨k.toNat, Int.toNat_of_nonneg (le_of_lt hpos)⟩
    simp [hle]

private lemma hasSum_int_neg_inv_sq :
    HasSum (fun k : ℤ => if k < 0 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) (Real.pi ^ 2 / 6) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr hasSum_int_pos_inv_sq
  convert h using 1
  funext k
  by_cases hk : k < 0
  · simp [hk]
  · simp [hk]

private lemma hasSum_int_inv_sq :
    HasSum (fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  have hadd := hasSum_int_pos_inv_sq.add hasSum_int_neg_inv_sq
  have hsum : Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 = Real.pi ^ 2 / 3 := by ring
  rw [hsum] at hadd
  convert hadd using 1
  funext k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hne : k ≠ 0 := ne_of_lt hk
    have hnpos : ¬ (0 < k) := not_lt.mpr (le_of_lt hk)
    simp [hne, hk, hnpos]
  · simp
  · have hne : k ≠ 0 := ne_of_gt hk
    have hnneg : ¬ (k < 0) := not_lt.mpr (le_of_lt hk)
    simp [hne, hk, hnneg]

end OMA.P_mo_227647

theorem OMA.solution : type_of% @OMA.S_mo_227647.main := by
  constructor
  · intro s hs
    constructor
    · intro c hc0 hsum
      have hle : ∀ k : ℤ, ‖c k‖ ^ 2 ≤ |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp [hc0]
        · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
            exact_mod_cast h1
          have hrpow : (1 : ℝ) ≤ |(k : ℝ)| ^ (2 * s) :=
            Real.one_le_rpow hk1 (by linarith)
          nlinarith [sq_nonneg ‖c k‖]
      have hsum' : Summable (fun k : ℤ => ‖c k‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun k => sq_nonneg _) hle hsum
      exact ⟨hsum', hsum'.tsum_le_tsum hle hsum⟩
    · refine ⟨fun k => if k = 1 then (1 : ℂ) else 0, by simp, ?_, ?_⟩
      · have heq : (fun k : ℤ => ‖if k = 1 then (1 : ℂ) else 0‖ ^ 2) =
            fun k : ℤ => if k = 1 then (1 : ℝ) else 0 := by
          funext k; split_ifs <;> simp
        rw [heq, tsum_ite_eq]
        norm_num
      · congr 1
        funext k
        by_cases hk : k = 1
        · subst hk; simp
        · simp [hk]
  · constructor
    · intro c hc0 hB_sum
      set a : ℤ → ℝ := fun k => if k = 0 then 0 else 1 / |(k : ℝ)|
      set b : ℤ → ℝ := fun k => |(k : ℝ)| * ‖c k‖
      have ha2 : (fun k : ℤ => (a k) ^ 2) =
          fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2 := by
        funext k
        by_cases hk : k = 0
        · simp [a, hk]
        · simp [a, hk, sq_abs]
      have hb2 : (fun k : ℤ => (b k) ^ 2) = fun k : ℤ => (k : ℝ) ^ 2 * ‖c k‖ ^ 2 := by
        funext k
        simp only [b, mul_pow, sq_abs]
      have hab : (fun k : ℤ => a k * b k) = fun k : ℤ => ‖c k‖ := by
        funext k
        by_cases hk : k = 0
        · subst hk; simp [a, b, hc0]
        · have hne : |(k : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
          simp only [a, b, if_neg hk]
          field_simp [hne]
      have hA_has : HasSum (fun k : ℤ => (a k) ^ 2) (Real.pi ^ 2 / 3) := by
        rw [ha2]; exact OMA.P_mo_227647.hasSum_int_inv_sq
      have hA_sum : Summable (fun k : ℤ => (a k) ^ 2) := hA_has.summable
      have hB_sum' : Summable (fun k : ℤ => (b k) ^ 2) := by rwa [hb2]
      have hS_sum : Summable (fun k : ℤ => ‖c k‖) := by
        have hdom : Summable (fun k : ℤ => ((a k) ^ 2 + (b k) ^ 2) / 2) :=
          (hA_sum.add hB_sum').div_const 2
        refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hdom
        rw [← congrFun hab k]
        nlinarith [sq_nonneg (a k - b k)]
      refine ⟨hS_sum, ?_⟩
      set A := Real.pi ^ 2 / 3
      set S := ∑' k : ℤ, ‖c k‖
      set B := ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2
      have hA_pos : 0 < A := by positivity [Real.pi_pos]
      set t := S / A
      have hquad_nn : 0 ≤ ∑' k : ℤ, (t * a k - b k) ^ 2 :=
        tsum_nonneg fun k => sq_nonneg _
      have hquad_eq : ∑' k : ℤ, (t * a k - b k) ^ 2 = t ^ 2 * A - 2 * t * S + B := by
        have hfun : (fun k : ℤ => (t * a k - b k) ^ 2) =
            fun k : ℤ => (t ^ 2 * (a k) ^ 2 - (2 * t) * ‖c k‖) + (b k) ^ 2 := by
          funext k
          have hmul : a k * b k = ‖c k‖ := congrFun hab k
          rw [← hmul]
          ring
        rw [hfun]
        have hs1 : Summable (fun k : ℤ => t ^ 2 * (a k) ^ 2) := hA_sum.mul_left (t ^ 2)
        have hs2 : Summable (fun k : ℤ => (2 * t) * ‖c k‖) := hS_sum.mul_left (2 * t)
        rw [Summable.tsum_add (hs1.sub hs2) hB_sum',
          Summable.tsum_sub hs1 hs2,
          tsum_mul_left, tsum_mul_left, hA_has.tsum_eq, hb2]
      rw [hquad_eq] at hquad_nn
      have hmul := mul_nonneg (le_of_lt hA_pos) hquad_nn
      have hsimp : A * (t ^ 2 * A - 2 * t * S + B) = A * B - S ^ 2 := by
        have hAne : A ≠ 0 := ne_of_gt hA_pos
        simp only [t]
        field_simp [hAne]
        ring
      linarith
    · refine ⟨fun k => if k = 0 then (0 : ℂ) else ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ), by simp, ?_, ?_, ?_⟩
      · have heq : (fun k : ℤ => (k : ℝ) ^ 2 *
            ‖if k = 0 then (0 : ℂ) else ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ)‖ ^ 2) =
            fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2 := by
          funext k
          by_cases hk : k = 0
          · simp [hk]
          · have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
            simp only [if_neg hk, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)]
            field_simp [hkne]
        rw [heq]
        exact OMA.P_mo_227647.hasSum_int_inv_sq.summable
      · have heq : (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ)‖) =
            fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2 := by
          funext k
          by_cases hk : k = 0
          · simp [hk]
          · simp only [if_neg hk, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)]
        rw [heq, OMA.P_mo_227647.hasSum_int_inv_sq.tsum_eq]
        positivity [Real.pi_pos]
      · have heq1 : (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ)‖) =
            fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2 := by
          funext k
          by_cases hk : k = 0
          · simp [hk]
          · simp only [if_neg hk, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)]
        have heq2 : (fun k : ℤ => (k : ℝ) ^ 2 *
            ‖if k = 0 then (0 : ℂ) else ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ)‖ ^ 2) =
            fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2 := by
          funext k
          by_cases hk : k = 0
          · simp [hk]
          · have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
            simp only [if_neg hk, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)]
            field_simp [hkne]
        rw [heq1, heq2, OMA.P_mo_227647.hasSum_int_inv_sq.tsum_eq]
        ring
