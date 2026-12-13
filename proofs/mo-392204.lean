import OMAStatements.S_mo_392204
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_392204

theorem OMA.solution : type_of% @OMA.S_mo_392204.main := by
  intro d α hα hαd
  have hβ_pos : 0 < d + 2 - α := by linarith
  have hβ_ne : d + 2 - α ≠ 0 := ne_of_gt hβ_pos
  refine ⟨fun β => ⟨fun h => by linarith, fun h => by linarith⟩, hβ_pos, ?_, ?_⟩
  · intro M C γ hM hC hbound
    set δ : ℝ := d - (d + 2 - α) * γ
    have hpow_le : ∀ lam : ℝ, 0 < lam → lam ^ δ ≤ C / M := by
      intro lam hlam
      have h1 := hbound lam hlam
      rw [← Real.rpow_mul (le_of_lt hlam), neg_mul_neg] at h1
      have hpos : 0 < lam ^ ((d + 2 - α) * γ) := Real.rpow_pos_of_pos hlam _
      rw [show lam ^ δ = lam ^ d / lam ^ ((d + 2 - α) * γ) by
        rw [← Real.rpow_sub hlam]]
      rw [div_le_div_iff₀ hpos hM]
      linarith
    have hδ_zero : δ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · set K : ℝ := max (C / M) 0 + 1
        have hK_pos : 0 < K := by linarith [le_max_right (C / M) 0]
        have hK_gt : C / M < K := by linarith [le_max_left (C / M) 0]
        set lam : ℝ := (K ^ (1 / (-δ)))⁻¹
        have hlam_pos : 0 < lam := inv_pos.mpr (Real.rpow_pos_of_pos hK_pos _)
        have hval : lam ^ δ = K := by
          dsimp only [lam]
          rw [Real.inv_rpow (le_of_lt (Real.rpow_pos_of_pos hK_pos _)),
            ← Real.rpow_neg (le_of_lt (Real.rpow_pos_of_pos hK_pos _)),
            ← Real.rpow_mul (le_of_lt hK_pos),
            one_div_mul_cancel (ne_of_gt (neg_pos.mpr hneg)), Real.rpow_one]
        linarith [hpow_le lam hlam_pos]
      · set K : ℝ := max (C / M) 0 + 1
        have hK_pos : 0 < K := by linarith [le_max_right (C / M) 0]
        have hK_gt : C / M < K := by linarith [le_max_left (C / M) 0]
        set lam : ℝ := K ^ (1 / δ)
        have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hK_pos _
        have hval : lam ^ δ = K := by
          dsimp only [lam]
          rw [← Real.rpow_mul (le_of_lt hK_pos),
            one_div_mul_cancel (ne_of_gt hpos), Real.rpow_one]
        linarith [hpow_le lam hlam_pos]
    have hmul : (d + 2 - α) * γ = d := by linarith
    calc
      γ = (d + 2 - α) * γ / (d + 2 - α) := by field_simp [hβ_ne]
      _ = d / (d + 2 - α) := by rw [hmul]
  · intro hα2
    rw [hα2]
    have hd_ne : d ≠ 0 := by linarith
    have heq : d + 2 - 2 = d := by ring
    rw [heq, div_self hd_ne]
