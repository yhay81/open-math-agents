import OMAStatements.S_mo_224628
import Mathlib

namespace OMA.P_mo_224628

open OMA.S_mo_224628

lemma dotProduct_g_nonneg {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsRiemannianMetric g)
    (v : Fin n → ℝ) : 0 ≤ dotProduct v (g.mulVec v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (hg.2 v hv)

lemma mulVec_sub_smul_one_symm {n : ℕ} {R g : Matrix (Fin n) (Fin n) ℝ}
    (hcomp : CompatibleMetric R g) (μ : ℝ) :
    (g * (R - μ • (1 : Matrix (Fin n) (Fin n) ℝ))).IsSymm := by
  rw [mul_sub, Matrix.mul_smul, mul_one]
  exact hcomp.2.sub (hcomp.1.1.smul μ)

lemma dotProduct_g_sq {n : ℕ} {S g : Matrix (Fin n) (Fin n) ℝ}
    (hgS : (g * S).IsSymm) (v : Fin n → ℝ) :
    dotProduct v (g.mulVec ((S ^ 2).mulVec v)) = dotProduct (S.mulVec v) (g.mulVec (S.mulVec v)) := by
  have h1 : g.mulVec ((S ^ 2).mulVec v) = (g * S).mulVec (S.mulVec v) := by
    rw [sq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  have h2 : dotProduct v ((g * S).mulVec (S.mulVec v)) =
      dotProduct (((g * S).transpose).mulVec v) (S.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h2, hgS]
  have h3 : (g * S).mulVec v = g.mulVec (S.mulVec v) := by
    rw [Matrix.mulVec_mulVec]
  rw [h3]
  have h4 : dotProduct (g.mulVec (S.mulVec v)) (S.mulVec v) =
      dotProduct (S.mulVec v) (g.mulVec (S.mulVec v)) := dotProduct_comm _ _
  exact h4

lemma diag_compatible {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (d : Fin n → ℝ)
    (hdiag : P.val * R * P⁻¹.val = Matrix.diagonal d) :
    CompatibleMetric R (P.val.transpose * P.val) := by
  have hR : P.val * R = Matrix.diagonal d * P.val := by
    calc P.val * R = P.val * R * (P⁻¹.val * P.val) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = (P.val * R * P⁻¹.val) * P.val := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal d * P.val := by rw [hdiag]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Matrix.isSymm_transpose_mul_self P.val
  · intro v hv
    have hPv : P.val.mulVec v ≠ 0 := by
      intro h0
      apply hv
      calc v = (P⁻¹.val * P.val).mulVec v := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        _ = P⁻¹.val.mulVec (P.val.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hdot : dotProduct v ((P.val.transpose * P.val).mulVec v) =
        dotProduct (P.val.mulVec v) (P.val.mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    rw [hdot]
    have hne : ∃ i, P.val.mulVec v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hPv (funext hall)
    rcases hne with ⟨i, hi⟩
    have hpos : 0 < P.val.mulVec v i * P.val.mulVec v i := mul_self_pos.mpr hi
    have hle : P.val.mulVec v i * P.val.mulVec v i ≤
        ∑ j : Fin n, P.val.mulVec v j * P.val.mulVec v j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (P.val.mulVec v j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hpos hle
  · have heq : P.val.transpose * P.val * R = P.val.transpose * Matrix.diagonal d * P.val := by
      rw [Matrix.mul_assoc, hR, Matrix.mul_assoc]
    rw [heq]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma exists_uncompatible {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, ∀ g : Matrix (Fin n) (Fin n) ℝ, ¬ CompatibleMetric R g := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i = i0 ∧ j = i1 then 1 else 0
  refine ⟨R, fun g hcomp => ?_⟩
  have hsymm : (g * R) i0 i1 = (g * R) i1 i0 := by
    have := congrFun (congrFun hcomp.2 i1) i0
    simpa [Matrix.transpose_apply] using this
  have hlhs : (g * R) i0 i1 = g i0 i0 := by
    rw [Matrix.mul_apply]
    have : ∀ k : Fin n, g i0 k * R k i1 = if k = i0 then g i0 i0 else 0 := by
      intro k
      by_cases hk : k = i0
      · subst hk; simp [R]
      · simp [R, hk]
    simp [this]
  have hrhs : (g * R) i1 i0 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [R, h01]
  have hg00 : g i0 i0 = 0 := by linarith
  let e0 : Fin n → ℝ := Pi.single i0 1
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrFun h i0
    simp [e0] at this
  have hpos := hcomp.1.2 e0 he0
  have hval : dotProduct e0 (g.mulVec e0) = g i0 i0 := by
    simp [e0, dotProduct, Matrix.mulVec, Pi.single_apply]
  linarith

end OMA.P_mo_224628

open OMA.S_mo_224628 OMA.P_mo_224628

theorem OMA.solution : type_of% @OMA.S_mo_224628.main := by
  refine ⟨?_, ?_, fun n hn => exists_uncompatible hn⟩
  · intro n R g hcomp
    refine ⟨?_, ?_⟩
    · intro μ v hv
      set S := R - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hgS : (g * S).IsSymm := mulVec_sub_smul_one_symm hcomp μ
      have hdot : dotProduct (S.mulVec v) (g.mulVec (S.mulVec v)) = 0 := by
        rw [← dotProduct_g_sq hgS v, hv, Matrix.mulVec_zero, dotProduct_zero]
      by_contra hne
      have hpos := hcomp.1.2 (S.mulVec v) hne
      linarith
    · intro a b v hb hv
      set S := R - a • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hgS : (g * S).IsSymm := mulVec_sub_smul_one_symm hcomp a
      have hsum : dotProduct (S.mulVec v) (g.mulVec (S.mulVec v)) +
          b ^ 2 * dotProduct v (g.mulVec v) = 0 := by
        have h1 : ((S ^ 2 + (b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v) =
            (S ^ 2).mulVec v + (b ^ 2) • v := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 : dotProduct v (g.mulVec ((S ^ 2).mulVec v + (b ^ 2) • v)) = 0 := by
          rw [← h1, hv, Matrix.mulVec_zero, dotProduct_zero]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          dotProduct_g_sq hgS v] at h2
        simpa [smul_eq_mul] using h2
      have hnonneg : 0 ≤ dotProduct (S.mulVec v) (g.mulVec (S.mulVec v)) :=
        dotProduct_g_nonneg hcomp.1 (S.mulVec v)
      by_contra hv0
      have hpos : 0 < dotProduct v (g.mulVec v) := hcomp.1.2 v hv0
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hmul : 0 < b ^ 2 * dotProduct v (g.mulVec v) := mul_pos hb2 hpos
      linarith
  · intro n R ⟨P, d, hdiag⟩
    exact ⟨P.val.transpose * P.val, diag_compatible R P d hdiag⟩
