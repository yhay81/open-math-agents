import OMAStatements.S_mo_306099
import Mathlib

open OMA.S_mo_306099 WeierstrassCurve

theorem OMA.solution : type_of% @OMA.S_mo_306099.main := by
  intro k _ _ _
  have hleg_Δ : ∀ l : k, (legendre l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
    intro l
    simp [legendre, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hleg_eq : ∀ (l x y : k), (legendre l).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - (1 + l) * x ^ 2 + l * x := by
    intro l x y
    simp only [legendre, WeierstrassCurve.Affine.equation_iff]
    constructor <;> intro h <;> linear_combination h
  have hpart3 : ∀ l m : k,
      (∃ C : VariableChange k, C • legendre m = legendre l ∧ C.r = 0 ∧
        C.t = 0 ∧ (C.u : k) ^ 2 + C.r = 1 ∧ (C.u : k) ^ 2 * C.s + C.t = 0) → l = m := by
    rintro l m ⟨C, hC, hr, ht, hu1, hs0⟩
    rw [hr, add_zero] at hu1
    rw [ht, add_zero, hu1, one_mul] at hs0
    have h4 := congr_arg WeierstrassCurve.a₄ hC
    simp [WeierstrassCurve.variableChange_a₄, legendre, hr, ht, hs0] at h4
    have hu4 : (C.u : k) ^ 4 = 1 := by
      calc (C.u : k) ^ 4 = ((C.u : k) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hu1]; ring
    rw [hu4, inv_one, one_mul] at h4
    exact h4.symm
  refine ⟨?_, ?_, ?_⟩
  -- Parts (1)-(4)
  · intro h2
    refine ⟨?_, ?_, hpart3, ?_⟩
    -- (1)
    · intro l hl0 hl1
      have hΔ : (legendre l).Δ ≠ 0 := by
        rw [hleg_Δ]
        have h16 : (16 : k) ≠ 0 := by
          have : (16 : k) = 2 ^ 4 := by norm_num
          rw [this]; exact pow_ne_zero 4 h2
        exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hl0)) (pow_ne_zero 2 (sub_ne_zero.mpr hl1))
      have h0eq : (legendre l).toAffine.Equation 0 0 := (hleg_eq l 0 0).mpr (by ring)
      have h1eq : (legendre l).toAffine.Equation 1 0 := (hleg_eq l 1 0).mpr (by ring)
      have h0ns : (legendre l).toAffine.Nonsingular 0 0 := by
        refine ⟨h0eq, Or.inl ?_⟩
        simp [legendre, WeierstrassCurve.Affine.polynomialX, Polynomial.evalEval_C, Polynomial.evalEval_X]
        exact hl0
      have h1ns : (legendre l).toAffine.Nonsingular 1 0 := by
        refine ⟨h1eq, Or.inl ?_⟩
        simp [legendre, WeierstrassCurve.Affine.polynomialX, Polynomial.evalEval_C, Polynomial.evalEval_X]
        intro h0
        apply hl1
        linear_combination h0
      have htwo : ∀ (x : k) (hx : (legendre l).toAffine.Nonsingular x 0),
          (2 : ℕ) • WeierstrassCurve.Affine.Point.some x 0 hx = 0 := by
        intro x hx
        rw [two_nsmul, ← neg_eq_iff_add_eq_zero]
        change WeierstrassCurve.Affine.Point.some x ((legendre l).toAffine.negY x 0) _ =
          WeierstrassCurve.Affine.Point.some x 0 hx
        congr 1
        simp [WeierstrassCurve.Affine.negY, legendre]
      exact ⟨hΔ, h0ns, h1ns, htwo 0 h0ns, htwo 1 h1ns⟩
    -- (2)
    · intro W P Q hΔ hP0 hQ0 hPQ h2P h2Q
      cases P with
      | zero => exact (hP0 rfl).elim
      | @some x1 y1 hPns =>
      cases Q with
      | zero => exact (hQ0 rfl).elim
      | @some x2 y2 hQns =>
      have hy1 : 2 * y1 + W.a₁ * x1 + W.a₃ = 0 := by
        rw [two_nsmul, ← neg_eq_iff_add_eq_zero] at h2P
        simp only [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
          WeierstrassCurve.Affine.negY, true_and] at h2P
        linear_combination -h2P
      have hy2 : 2 * y2 + W.a₁ * x2 + W.a₃ = 0 := by
        rw [two_nsmul, ← neg_eq_iff_add_eq_zero] at h2Q
        simp only [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
          WeierstrassCurve.Affine.negY, true_and] at h2Q
        linear_combination -h2Q
      have hxne : x2 - x1 ≠ 0 := by
        intro hx
        have hxeq : x1 = x2 := (sub_eq_zero.mp hx).symm
        subst hxeq
        have hy_eq : y1 = y2 := by
          have : 2 * (y1 - y2) = 0 := by linear_combination hy1 - hy2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
        exact hPQ (by subst hy_eq; rfl)
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x2 - x1) (by omega : 0 < 2)
      have hu_ne : u ≠ 0 := fun h => hxne (by rw [← hu, h]; ring)
      let s : k := (y2 - y1) / (x2 - x1)
      have hs_eq : 2 * s + W.a₁ = 0 := by
        dsimp only [s]
        field_simp [hxne]
        linear_combination hy2 - hy1
      let C : VariableChange k := ⟨Units.mk0 u hu_ne, x1, s, y1⟩
      have hW'a1 : (C • W).a₁ = 0 := by
        simp only [C, WeierstrassCurve.variableChange_a₁]
        have : W.a₁ + 2 * s = 0 := by linear_combination hs_eq
        rw [this, mul_zero]
      have hW'a3 : (C • W).a₃ = 0 := by
        simp only [C, WeierstrassCurve.variableChange_a₃]
        have : W.a₃ + x1 * W.a₁ + 2 * y1 = 0 := by linear_combination hy1
        rw [this, mul_zero]
      have heq1 : y1 ^ 2 + W.a₁ * x1 * y1 + W.a₃ * y1 =
          x1 ^ 3 + W.a₂ * x1 ^ 2 + W.a₄ * x1 + W.a₆ := by
        simpa [WeierstrassCurve.Affine.equation_iff] using hPns.left
      have heq2 : y2 ^ 2 + W.a₁ * x2 * y2 + W.a₃ * y2 =
          x2 ^ 3 + W.a₂ * x2 ^ 2 + W.a₄ * x2 + W.a₆ := by
        simpa [WeierstrassCurve.Affine.equation_iff] using hQns.left
      have hW'a6 : (C • W).a₆ = 0 := by
        simp only [C, WeierstrassCurve.variableChange_a₆]
        have : W.a₆ + x1 * W.a₄ + x1 ^ 2 * W.a₂ + x1 ^ 3 - y1 * W.a₃ - y1 ^ 2 - x1 * y1 * W.a₁ = 0 := by
          linear_combination -heq1
        rw [this, mul_zero]
      have hys : y2 = s * (x2 - x1) + y1 := by
        dsimp only [s]; field_simp [hxne]; ring
      have hu2 : (C.u : k) ^ 2 = x2 - x1 := hu
      have hW'sum : (C • W).a₂ + (C • W).a₄ = -1 := by
        have hsub : (C • W).a₂ + (C • W).a₄ + 1 =
            ((u : k)⁻¹) ^ 6 * (x2 ^ 3 + W.a₂ * x2 ^ 2 + W.a₄ * x2 + W.a₆ -
              (y2 ^ 2 + W.a₁ * x2 * y2 + W.a₃ * y2)) := by
          simp only [C, WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₄,
            Units.val_inv_eq_inv_val, Units.val_mk0]
          have hu6 : (u : k) ^ 6 = (x2 - x1) ^ 3 := by
            calc (u : k) ^ 6 = ((u : k) ^ 2) ^ 3 := by ring
              _ = (x2 - x1) ^ 3 := by rw [hu]
          have ha1_eq : W.a₁ = -2 * s := by linear_combination hs_eq
          have ha3_eq : W.a₃ = 2 * s * x1 - 2 * y1 := by linear_combination hy1 - x1 * ha1_eq
          have ha6_eq : W.a₆ = y1 ^ 2 + W.a₁ * x1 * y1 + W.a₃ * y1 - (x1 ^ 3 + W.a₂ * x1 ^ 2 + W.a₄ * x1) := by
            linear_combination -heq1
          have hu_pow4 : (u : k) ^ 4 = (x2 - x1) ^ 2 := by
            calc (u : k) ^ 4 = ((u : k) ^ 2) ^ 2 := by ring
              _ = (x2 - x1) ^ 2 := by rw [hu]
          rw [inv_pow, inv_pow, inv_pow, hu, hu_pow4, hu6, hys, ha6_eq, ha3_eq, ha1_eq]
          field_simp [hxne]
          ring
        rw [heq2, sub_self, mul_zero] at hsub
        linear_combination hsub
      let l : k := (C • W).a₄
      have hCW : C • W = legendre l := by
        ext
        · exact hW'a1
        · change (C • W).a₂ = -(1 + l); linear_combination hW'sum
        · exact hW'a3
        · rfl
        · exact hW'a6
      have hΔ' : (legendre l).Δ ≠ 0 := by
        rw [← hCW, WeierstrassCurve.variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 (inv_ne_zero hu_ne)) hΔ
      rw [hleg_Δ] at hΔ'
      have hl0 : l ≠ 0 := fun h => hΔ' (by rw [h]; ring)
      have hl1 : l ≠ 1 := fun h => hΔ' (by rw [h]; ring)
      have hIso : IsoToLegendre W (.some x1 y1 hPns) (.some x2 y2 hQns) l := by
        refine ⟨C, hCW, ?_, ?_, ?_, ?_⟩
        · exact hPns
        · have hxQ : (C.u : k) ^ 2 + C.r = x2 := by change u ^ 2 + x1 = x2; rw [hu]; ring
          have hyQ : (C.u : k) ^ 2 * C.s + C.t = y2 := by
            change u ^ 2 * s + y1 = y2; rw [hu, hys]; ring
          rw [hxQ, hyQ]; exact hQns
        · rfl
        · congr 1
          · change x2 = u ^ 2 + x1; rw [hu]; ring
          · change y2 = u ^ 2 * s + y1; rw [hu, hys]; ring
      refine ⟨l, ⟨hl0, hl1, hIso⟩, ?_⟩
      rintro m ⟨_, _, C', hC', hP'ns, hQ'ns, hP'eq, hQ'eq⟩
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hP'eq hQ'eq
      let D : VariableChange k := C' * C⁻¹
      have hCr : C'.r = C.r := hP'eq.1.symm
      have hCt : C'.t = C.t := hP'eq.2.symm
      have hCu2 : (C'.u : k) ^ 2 = (C.u : k) ^ 2 := by
        have h1 : (C.u : k) ^ 2 + C.r = (C'.u : k) ^ 2 + C'.r :=
          (show (C.u : k) ^ 2 + C.r = x2 by change u ^ 2 + x1 = x2; rw [hu]; ring).trans hQ'eq.1
        rw [hCr] at h1; exact add_right_cancel h1.symm
      have hCs : C'.s = C.s := by
        have h1 : (C.u : k) ^ 2 * C.s + C.t = (C'.u : k) ^ 2 * C'.s + C'.t :=
          (show (C.u : k) ^ 2 * C.s + C.t = y2 by change u ^ 2 * s + y1 = y2; rw [hu, hys]; ring).trans hQ'eq.2
        rw [hCt, hCu2] at h1
        exact mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero) (add_right_cancel h1.symm)
      have hD_u : (D.u : k) ^ 2 = 1 := by
        simp [D, VariableChange.mul_def, VariableChange.inv_def, mul_pow, inv_pow, hCu2]
      have hD_r : D.r = 0 := by
        simp [D, VariableChange.mul_def, VariableChange.inv_def, hCr]
      have hD_s : D.s = 0 := by
        simp [D, VariableChange.mul_def, VariableChange.inv_def, hCs]
        ring
      have hD_t : D.t = 0 := by
        simp [D, VariableChange.mul_def, VariableChange.inv_def, hCr, hCt, hCs]
        ring
      apply hpart3 m l
      refine ⟨D, ?_, hD_r, hD_t, ?_, ?_⟩
      · rw [mul_smul, ← hCW, inv_smul_smul, hC']
      · rw [hD_u, hD_r, add_zero]
      · rw [hD_u, hD_s, hD_t, mul_zero, add_zero]
    -- (4)
    · intro l _
      have hΔ : (legendre l).Δ ≠ 0 := (legendre l).isUnit_Δ.ne_zero
      rw [hleg_Δ] at hΔ
      have h16 : (16 : k) ≠ 0 := fun h => hΔ (by rw [h]; ring)
      have hl0 : l ≠ 0 := fun h => hΔ (by rw [h]; ring)
      have hl1 : l - 1 ≠ 0 := fun h => hΔ (by rw [h]; ring)
      have hc4 : (legendre l).c₄ = 16 * (l ^ 2 - l + 1) := by
        simp [legendre, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        ring
      change (↑(legendre l).Δ'⁻¹ : k) * (legendre l).c₄ ^ 3 = _
      rw [Units.val_inv_eq_inv_val]
      change ((legendre l).Δ)⁻¹ * (legendre l).c₄ ^ 3 = _
      rw [hleg_Δ, hc4]
      field_simp [h16, hl0, hl1]
      ring
  -- Part (5)
  · intro W _ hj0 hj1728 C hC
    have hc4_eq : ((C.u : k)⁻¹) ^ 4 * W.c₄ = W.c₄ := by
      have h := congr_arg WeierstrassCurve.c₄ hC
      simpa [WeierstrassCurve.variableChange_c₄] using h
    have hc6_eq : ((C.u : k)⁻¹) ^ 6 * W.c₆ = W.c₆ := by
      have h := congr_arg WeierstrassCurve.c₆ hC
      simpa [WeierstrassCurve.variableChange_c₆] using h
    have hc4_ne : W.c₄ ≠ 0 := by
      intro h0; apply hj0; simp [WeierstrassCurve.j, h0]
    have hc6_ne : W.c₆ ≠ 0 := by
      intro h0
      apply hj1728
      have hrel : W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
        simp [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      rw [h0] at hrel
      simp only [WeierstrassCurve.j, Units.val_mul]
      have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
      have : (W.c₄ ^ 3 : k) = 1728 * W.Δ := by linear_combination hrel
      rw [show (↑W.Δ'⁻¹ : k) = W.Δ⁻¹ from Units.val_inv_eq_inv_val W.Δ', this]
      field_simp [hΔ]
    have hu4 : (C.u : k) ^ 4 = 1 := by
      have h1 : ((C.u : k)⁻¹) ^ 4 = 1 := mul_right_cancel₀ hc4_ne (by simpa using hc4_eq)
      rw [inv_pow] at h1
      exact inv_eq_one.mp h1
    have hu6 : (C.u : k) ^ 6 = 1 := by
      have h1 : ((C.u : k)⁻¹) ^ 6 = 1 := mul_right_cancel₀ hc6_ne (by simpa using hc6_eq)
      rw [inv_pow] at h1
      exact inv_eq_one.mp h1
    have hu2 : (C.u : k) ^ 2 = 1 := by
      have h : (C.u : k) ^ 4 * (C.u : k) ^ 2 = (C.u : k) ^ 6 := by ring
      rw [hu4, hu6, one_mul] at h
      exact h
    have hu_pm : (C.u : k) = 1 ∨ (C.u : k) = -1 := sq_eq_one_iff.mp hu2
    have ha1 := congr_arg WeierstrassCurve.a₁ hC
    have ha2 := congr_arg WeierstrassCurve.a₂ hC
    have ha3 := congr_arg WeierstrassCurve.a₃ hC
    have ha4 := congr_arg WeierstrassCurve.a₄ hC
    have hb2 := congr_arg WeierstrassCurve.b₂ hC
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_b₂, Units.val_inv_eq_inv_val] at ha1 ha2 ha3 ha4 hb2
    by_cases h2k : (2 : k) = 0
    · have hu1 : (C.u : k) = 1 := by
        have hsq : ((C.u : k) - 1) ^ 2 = 0 := by
          calc ((C.u : k) - 1) ^ 2 = (C.u : k) ^ 2 - 2 * (C.u : k) + 1 := by ring
            _ = 1 - 0 * (C.u : k) + 1 := by rw [hu2, h2k]
            _ = 2 := by ring
            _ = 0 := h2k
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
      have h1ne : W.a₁ ≠ 0 := by
        intro h1
        apply hc4_ne
        have : W.c₄ = W.a₁ ^ 4 := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          have h4 : (4 : k) = 0 := by rw [show (4 : k) = 2 * 2 by norm_num, h2k, zero_mul]
          have h24 : (24 : k) = 0 := by rw [show (24 : k) = 2 * 12 by norm_num, h2k, zero_mul]
          ring_nf
          simp [h2k, show (8 : k) = 2 * 4 by norm_num, show (16 : k) = 2 * 8 by norm_num,
            show (48 : k) = 2 * 24 by norm_num, h4, h24]
        rw [this, h1]; ring
      have hr0 : C.r = 0 := by
        rw [hu1, inv_one, one_pow, one_mul] at ha3
        have : C.r * W.a₁ = 0 := by
          linear_combination ha3 - C.t * h2k
        exact (mul_eq_zero.mp this).resolve_right h1ne
      have hs0_or : C.s = 0 ∨ C.s = W.a₁ := by
        rw [hu1, inv_one, one_pow, one_mul, hr0] at ha2
        have : C.s * (C.s + W.a₁) = 0 := by
          linear_combination -ha2
        rcases mul_eq_zero.mp this with hs0 | hssa
        · exact Or.inl hs0
        · exact Or.inr (by linear_combination hssa - W.a₁ * h2k)
      rcases hs0_or with hs0 | hse
      · left
        have ht0 : C.t = 0 := by
          rw [hu1, inv_one, one_pow, one_mul, hr0, hs0] at ha4
          have : C.t * W.a₁ = 0 := by linear_combination -ha4
          exact (mul_eq_zero.mp this).resolve_right h1ne
        intro x y; simp [hu1, hr0, hs0, ht0]
      · right
        have hte : C.t = W.a₃ := by
          rw [hu1, inv_one, one_pow, one_mul, hr0, hse] at ha4
          have : (C.t - W.a₃) * W.a₁ = 0 := by
            linear_combination -ha4 - (W.a₁ * C.t + W.a₁ * W.a₃) * h2k
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1ne)
        intro x y
        simp only [hu1, hr0, hse, hte, WeierstrassCurve.Affine.negY]
        constructor
        · ring
        · linear_combination (y + W.a₁ * x + W.a₃) * h2k
    · rcases hu_pm with hu1 | hum1
      · left
        have h2s : 2 * C.s = 0 := by
          rw [hu1, inv_one, one_mul] at ha1; linear_combination ha1
        have hs0 : C.s = 0 := (mul_eq_zero.mp h2s).resolve_left h2k
        have h3r : 3 * C.r = 0 := by
          rw [hu1, inv_one, one_pow, one_mul, hs0] at ha2
          linear_combination ha2
        have hr0 : C.r = 0 := by
          by_cases h3k : (3 : k) = 0
          · have hb2ne : W.b₂ ≠ 0 := by
              intro h0
              apply hc4_ne
              simp [WeierstrassCurve.c₄, h0, show (24 : k) = 3 * 8 by norm_num, h3k]
            have hb4 := congr_arg WeierstrassCurve.b₄ hC
            simp only [WeierstrassCurve.variableChange_b₄, Units.val_inv_eq_inv_val,
              hu1, inv_one, one_pow, one_mul] at hb4
            have : C.r * W.b₂ = 0 := by
              linear_combination hb4 - 2 * C.r ^ 2 * h3k
            exact (mul_eq_zero.mp this).resolve_right hb2ne
          · exact (mul_eq_zero.mp h3r).resolve_left h3k
        have ht0 : C.t = 0 := by
          rw [hu1, inv_one, one_pow, one_mul, hr0] at ha3
          have : 2 * C.t = 0 := by linear_combination ha3
          exact (mul_eq_zero.mp this).resolve_left h2k
        intro x y; simp [hu1, hr0, hs0, ht0]
      · right
        have hse : C.s = -W.a₁ := by
          rw [hum1, inv_neg, inv_one] at ha1
          have : 2 * (C.s + W.a₁) = 0 := by linear_combination -ha1
          have := (mul_eq_zero.mp this).resolve_left h2k
          linear_combination this
        have hr0 : C.r = 0 := by
          rw [hum1, inv_neg, inv_one, hse] at ha2
          have : 3 * C.r = 0 := by linear_combination ha2
          by_cases h3k : (3 : k) = 0
          · have hb2ne : W.b₂ ≠ 0 := by
              intro h0; apply hc4_ne
              simp [WeierstrassCurve.c₄, h0, show (24 : k) = 3 * 8 by norm_num, h3k]
            have hb4 := congr_arg WeierstrassCurve.b₄ hC
            simp only [WeierstrassCurve.variableChange_b₄, Units.val_inv_eq_inv_val,
              hum1, inv_neg, inv_one] at hb4
            have : C.r * W.b₂ = 0 := by linear_combination hb4 - 2 * C.r ^ 2 * h3k
            exact (mul_eq_zero.mp this).resolve_right hb2ne
          · exact (mul_eq_zero.mp this).resolve_left h3k
        have hte : C.t = -W.a₃ := by
          rw [hum1, inv_neg, inv_one, hr0] at ha3
          have : 2 * (C.t + W.a₃) = 0 := by linear_combination -ha3
          have := (mul_eq_zero.mp this).resolve_left h2k
          linear_combination this
        intro x y
        simp only [hum1, hr0, hse, hte, WeierstrassCurve.Affine.negY]
        constructor <;> ring
  -- Part (6)
  · intro W
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆] <;> ring
