import OMAStatements.S_mo_331881
import Mathlib.Tactic.Ring

open OMA.S_mo_331881

theorem OMA.solution : type_of% @OMA.S_mo_331881.main := by
  intro A L _ _ _ act bracket hadd hsub hleib hsmul hbr_self hbr_skew hbr_leib hbr_act hjac ω f
  have hd1_skew : ∀ V W, d1 act bracket ω V W = -d1 act bracket ω W V := by
    intro V W
    simp only [d1, hbr_skew V W, map_neg]
    ring
  have hd1_smul_right : ∀ g V W, d1 act bracket ω V (g • W) = g * d1 act bracket ω V W := by
    intro g V W
    simp only [d1, map_smul, smul_eq_mul, hleib, hsmul, hbr_leib, map_add]
    ring
  refine ⟨?_, hd1_skew, hd1_smul_right, ?_, ?_, ?_⟩
  · intro V
    simp only [d1, hbr_self V, map_zero, sub_self]
  · intro g V W
    rw [hd1_skew (g • V) W, hd1_smul_right g W V, hd1_skew W V]
    ring
  · intro V W
    rw [hbr_act V W f]
    ring
  · intro U V W
    have hact_zero : ∀ X, act X 0 = 0 := by
      intro X
      have h := hsub X 0 0
      simpa using h
    have hact_one : ∀ X, act X 1 = 0 := by
      intro X
      have h := hleib X 1 1
      have h2 : act X 1 = act X 1 + act X 1 := by simpa using h
      have h3 : act X 1 + act X 1 - act X 1 = act X 1 - act X 1 := congrArg (· - act X 1) h2.symm
      simpa using h3
    have hact_neg_one : ∀ X, act X (-1) = 0 := by
      intro X
      have h := hsub X 0 1
      rw [zero_sub, hact_zero, hact_one, sub_zero] at h
      exact h
    have hbr_neg : ∀ X Y, bracket X (-Y) = -bracket X Y := by
      intro X Y
      have h := hbr_leib X (-1) Y
      rw [neg_one_smul, neg_one_smul, hact_neg_one, zero_smul, add_zero] at h
      exact h
    simp only [d2, d1]
    have hjac_ω : ω (bracket U (bracket V W)) + ω (bracket V (bracket W U)) +
        ω (bracket W (bracket U V)) = 0 := by
      rw [← map_add, ← map_add, hjac U V W, map_zero]
    have h1 : ω (bracket (bracket U V) W) = -ω (bracket W (bracket U V)) := by
      rw [hbr_skew (bracket U V) W, map_neg]
    have h2 : ω (bracket (bracket U W) V) = ω (bracket V (bracket W U)) := by
      rw [hbr_skew (bracket U W) V, hbr_skew U W, hbr_neg V (bracket W U), neg_neg]
    have h3 : ω (bracket (bracket V W) U) = -ω (bracket U (bracket V W)) := by
      rw [hbr_skew (bracket V W) U, map_neg]
    rw [h1, h2, h3]
    have hsum :
        act U (act V (ω W) - act W (ω V) - ω (bracket V W)) -
        act V (act U (ω W) - act W (ω U) - ω (bracket U W)) +
        act W (act U (ω V) - act V (ω U) - ω (bracket U V)) -
        (act (bracket U V) (ω W) - act W (ω (bracket U V)) - -ω (bracket W (bracket U V))) +
        (act (bracket U W) (ω V) - act V (ω (bracket U W)) - ω (bracket V (bracket W U))) -
        (act (bracket V W) (ω U) - act U (ω (bracket V W)) - -ω (bracket U (bracket V W))) =
        -(ω (bracket U (bracket V W)) + ω (bracket V (bracket W U)) +
          ω (bracket W (bracket U V))) := by
      simp only [hsub, hbr_act]
      ring
    rw [hsum, hjac_ω, neg_zero]
