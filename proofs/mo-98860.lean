import OMAStatements.S_mo_98860
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  open Matrix in
  intro n A b hA hb
  dsimp only
  set c : ℝ := b ⬝ᵥ (A⁻¹ *ᵥ b)
  set xStar : Fin n → ℝ := c⁻¹ • (A⁻¹ *ᵥ b)
  have hAinv : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hc_pos : 0 < c := by
    have := hAinv.dotProduct_mulVec_pos hb
    simpa [c] using this
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAxStar : A *ᵥ xStar = c⁻¹ • b := by
    simp only [xStar, mulVec_smul, mulVec_mulVec, hAAinv, one_mulVec]
  have hbxStar : b ⬝ᵥ xStar = 1 := by
    simp only [xStar, dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hc_ne
  have hval : xStar ⬝ᵥ (A *ᵥ xStar) = c⁻¹ := by
    rw [hAxStar, dotProduct_smul, smul_eq_mul, dotProduct_comm, hbxStar, mul_one]
  refine ⟨hc_pos, hbxStar, hval, ?_⟩
  intro x hbx
  set y : Fin n → ℝ := x - xStar
  have hx_eq : x = xStar + y := by simp [y]
  have hby : b ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_sub, hbx, hbxStar, sub_self]
  have hAT : Aᵀ = A := by
    ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congr_fun (congr_fun hA.1 i) j
  have hcross1 : y ⬝ᵥ (A *ᵥ xStar) = 0 := by
    rw [hAxStar, dotProduct_smul, smul_eq_mul, dotProduct_comm, hby, mul_zero]
  have hcross2 : xStar ⬝ᵥ (A *ᵥ y) = 0 := by
    have : xStar ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ xStar) ⬝ᵥ y := by
      rw [dotProduct_mulVec, mulVec_transpose]
    rw [this, hAT, hAxStar, smul_dotProduct, smul_eq_mul, hby, mul_zero]
  have hexpand : x ⬝ᵥ (A *ᵥ x) = xStar ⬝ᵥ (A *ᵥ xStar) + y ⬝ᵥ (A *ᵥ y) := by
    conv_lhs => rw [hx_eq]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hcross2]
    ring
  have hy_nonneg : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg y
  constructor
  · linarith
  · constructor
    · intro heq
      have hy0 : y ⬝ᵥ (A *ᵥ y) = 0 := by linarith
      by_contra hne
      have hyne : y ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < y ⬝ᵥ (A *ᵥ y) := by simpa using hA.dotProduct_mulVec_pos hyne
      linarith
    · intro hxeq
      rw [hxeq]
