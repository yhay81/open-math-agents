import OMAStatements.S_mo_347929
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

private lemma one_le_mul_of_biLip {A B : Type} [MetricSpace A] [MetricSpace B] [Nontrivial A]
    (h : A ≃ B) (K Ki : NNReal) (hK : LipschitzWith K h) (hKi : LipschitzWith Ki h.symm) :
    1 ≤ (K : ℝ) * (Ki : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have h1 : dist (h x) (h y) ≤ (K : ℝ) * dist x y := hK.dist_le_mul x y
  have h2 : dist x y ≤ (Ki : ℝ) * dist (h x) (h y) := by
    simpa [h.symm_apply_apply] using hKi.dist_le_mul (h x) (h y)
  have h3 : dist x y ≤ ((K : ℝ) * (Ki : ℝ)) * dist x y := by
    calc
      dist x y ≤ (Ki : ℝ) * dist (h x) (h y) := h2
      _ ≤ (Ki : ℝ) * ((K : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left h1 Ki.coe_nonneg
      _ = ((K : ℝ) * (Ki : ℝ)) * dist x y := by ring
  nlinarith

private lemma one_le_max_of_one_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a * b) :
    1 ≤ max a b := by
  have hm : 0 ≤ max a b := le_trans ha (le_max_left a b)
  have hsq : 1 ≤ max a b * max a b :=
    le_trans h (mul_le_mul (le_max_left a b) (le_max_right a b) hb hm)
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g Kf Kfi Kg Kgi hf hfi hg hgi
  have hKf : 1 ≤ (Kf : ℝ) * (Kfi : ℝ) := one_le_mul_of_biLip f Kf Kfi hf hfi
  have hMf : 1 ≤ max (Kf : ℝ) (Kfi : ℝ) :=
    one_le_max_of_one_le_mul Kf.coe_nonneg Kfi.coe_nonneg hKf
  have : Nontrivial Y := f.injective.nontrivial
  have hKg : 1 ≤ (Kg : ℝ) * (Kgi : ℝ) := one_le_mul_of_biLip g Kg Kgi hg hgi
  have hMg : 1 ≤ max (Kg : ℝ) (Kgi : ℝ) :=
    one_le_max_of_one_le_mul Kg.coe_nonneg Kgi.coe_nonneg hKg
  have hgf : LipschitzWith (Kg * Kf) (g ∘ f) := hg.comp hf
  have hfigi : LipschitzWith (Kfi * Kgi) (f.symm ∘ g.symm) := hfi.comp hgi
  refine ⟨hKf, Real.log_nonneg hMf, hgf, hfigi, ?_⟩
  have hprod : 1 ≤ ((Kg * Kf : NNReal) : ℝ) * ((Kfi * Kgi : NNReal) : ℝ) :=
    one_le_mul_of_biLip (f.trans g) (Kg * Kf) (Kfi * Kgi) hgf hfigi
  have hMfg_pos : 0 < max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ) := by
    have h1 := one_le_max_of_one_le_mul (Kg * Kf).coe_nonneg (Kfi * Kgi).coe_nonneg hprod
    linarith
  have hle : max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ) ≤
      max (Kf : ℝ) (Kfi : ℝ) * max (Kg : ℝ) (Kgi : ℝ) := by
    apply max_le
    · push_cast
      rw [mul_comm]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) Kg.coe_nonneg (by linarith)
    · push_cast
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) Kgi.coe_nonneg (by linarith)
  calc
    Real.log (max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ))
        ≤ Real.log (max (Kf : ℝ) (Kfi : ℝ) * max (Kg : ℝ) (Kgi : ℝ)) :=
        Real.log_le_log hMfg_pos hle
    _ = Real.log (max (Kf : ℝ) (Kfi : ℝ)) + Real.log (max (Kg : ℝ) (Kgi : ℝ)) :=
        Real.log_mul (by linarith) (by linarith)
