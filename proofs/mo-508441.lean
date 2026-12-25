import OMAStatements.S_mo_508441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508441.main := by
  have hcob_coc : ∀ {G A} [Group G] [CommGroup A] (ρ : G →* MulAut A) (f : G → G → A),
      OMA.S_mo_508441.isTwoCoboundary ρ f → OMA.S_mo_508441.isTwoCocycle ρ f := by
    intro G A _ _ ρ f ⟨c, hc⟩ g h k
    rw [hc h k, hc g (h * k), hc (g * h) k, hc g h]
    simp only [map_mul, map_inv]
    have hact : ρ g (ρ h (c k)) = ρ (g * h) (c k) := by rw [map_mul]; rfl
    have hact2 : (ρ g * ρ h) (c k) = ρ (g * h) (c k) := by rw [← map_mul]
    rw [hact, hact2, mul_assoc g h k]
    have hcancel : ∀ (x y z w t u : A),
        x * y * z⁻¹ * (z * w * t⁻¹) = x * u * t⁻¹ * (y * w * u⁻¹) := by
      intro x y z w t u
      calc x * y * z⁻¹ * (z * w * t⁻¹)
          = x * y * w * t⁻¹ * (z⁻¹ * z) := by ac_rfl
        _ = x * y * w * t⁻¹ := by rw [inv_mul_cancel, mul_one]
        _ = x * y * w * t⁻¹ * (u * u⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = x * u * t⁻¹ * (y * w * u⁻¹) := by ac_rfl
    exact hcancel _ _ _ _ _ _
  refine ⟨hcob_coc, ?_, ?_, ?_⟩
  · intro G A _ _ ρ
    refine ⟨fun _ _ _ ↦ by simp, ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩, ?_, ?_, ?_, ?_⟩
    · intro f₁ f₂ h1 h2 g h k
      simp only [map_mul]
      calc ρ g (f₁ h k) * ρ g (f₂ h k) * (f₁ g (h * k) * f₂ g (h * k))
          = (ρ g (f₁ h k) * f₁ g (h * k)) * (ρ g (f₂ h k) * f₂ g (h * k)) := by ac_rfl
        _ = (f₁ (g * h) k * f₁ g h) * (f₂ (g * h) k * f₂ g h) := by rw [h1 g h k, h2 g h k]
        _ = f₁ (g * h) k * f₂ (g * h) k * (f₁ g h * f₂ g h) := by ac_rfl
    · intro f hf g h k
      simp only [map_inv]
      have h1 := congrArg Inv.inv (hf g h k)
      simpa [mul_inv_rev, mul_comm] using h1
    · intro f₁ f₂ ⟨c₁, h1⟩ ⟨c₂, h2⟩
      refine ⟨fun g ↦ c₁ g * c₂ g, fun g h ↦ ?_⟩
      dsimp only
      rw [h1 g h, h2 g h, map_mul, mul_inv]
      ac_rfl
    · intro f ⟨c, hc⟩
      refine ⟨fun g ↦ (c g)⁻¹, fun g h ↦ ?_⟩
      dsimp only
      rw [hc g h, map_inv, inv_inv]
      simp only [mul_inv_rev, inv_inv]
      rw [mul_comm (c (g * h)), mul_comm (c g)⁻¹]
  · have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hconj1 : ∀ z : ℂˣ, (OMA.S_mo_508441.conjAut (Multiplicative.ofAdd (1 : ZMod 2)) z).1 = starRingEnd ℂ z.1 := by
      intro z
      unfold OMA.S_mo_508441.conjAut
      simp
    have hconj0 : ∀ z : ℂˣ, OMA.S_mo_508441.conjAut (Multiplicative.ofAdd (0 : ZMod 2)) z = z := by
      intro z
      unfold OMA.S_mo_508441.conjAut
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro g h k
      rcases hcases (Multiplicative.toAdd g) with hg | hg <;>
        rcases hcases (Multiplicative.toAdd h) with hh | hh <;>
        rcases hcases (Multiplicative.toAdd k) with hk | hk
      all_goals
        apply Units.ext
        have h1 := toAdd_mul g h
        have h2 := toAdd_mul h k
        simp only [OMA.S_mo_508441.quatCocycle, Units.val_mul, h1, h2, hg, hh, hk]
        have hg' : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
        rw [hg', hg]
        first
          | (rw [hconj0]; norm_num)
          | (rw [hconj1]; norm_num)
    · rintro ⟨c, hc⟩
      have h00 := hc (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0)
      have h11 := hc (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      have h00v : (1 : ℂ) = (c (Multiplicative.ofAdd 0)).1 := by
        have h := congrArg Units.val h00
        simp only [OMA.S_mo_508441.quatCocycle, toAdd_ofAdd, zero_ne_one, false_and, ↓reduceIte,
          Units.val_one, hconj0, show Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd 0 = Multiplicative.ofAdd 0 by decide,
          Units.val_mul, Units.val_inv_eq_inv_val] at h
        have hc0ne : (c (Multiplicative.ofAdd 0)).1 ≠ 0 := Units.ne_zero _
        field_simp [hc0ne] at h
        exact h
      have h11v : (-1 : ℂ) = starRingEnd ℂ (c (Multiplicative.ofAdd 1)).1 * (c (Multiplicative.ofAdd 1)).1 := by
        have h := congrArg Units.val h11
        simp only [OMA.S_mo_508441.quatCocycle, toAdd_ofAdd, and_self, ↓reduceIte,
          Units.val_neg, Units.val_one,
          show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 0 by decide,
          Units.val_mul, Units.val_inv_eq_inv_val, ← h00v, inv_one, mul_one] at h
        rwa [hconj1] at h
      have hre := congrArg Complex.re h11v
      have hsq : (starRingEnd ℂ (c (Multiplicative.ofAdd 1)).1 * (c (Multiplicative.ofAdd 1)).1).re =
          (c (Multiplicative.ofAdd 1)).1.re ^ 2 + (c (Multiplicative.ofAdd 1)).1.im ^ 2 := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hsq] at hre
      have : (-1 : ℝ) = (c (Multiplicative.ofAdd 1)).1.re ^ 2 + (c (Multiplicative.ofAdd 1)).1.im ^ 2 := by
        simpa using hre
      nlinarith [sq_nonneg (c (Multiplicative.ofAdd 1)).1.re, sq_nonneg (c (Multiplicative.ofAdd 1)).1.im]
    · refine ⟨fun _ ↦ 1, fun g h ↦ ?_⟩
      simp only [map_one, mul_one, inv_one, OMA.S_mo_508441.quatCocycle]
      split_ifs <;> simp
  · intro m n
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨LaurentPolynomial.T n, LaurentPolynomial.T (-n), ?_, ?_⟩, rfl⟩
      · rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      · rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    · exact (LaurentPolynomial.T_add m n).symm
    · rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
