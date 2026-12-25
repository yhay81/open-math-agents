import OMAStatements.S_mo_149815
import Mathlib

namespace OMA.P_mo_149815

open OMA.S_mo_149815

lemma sq_mem (u : ℚˣ) : u ^ 2 ∈ sqSub := ⟨u, rfl⟩

lemma inv_eq_self_quot (u : ℚˣ) :
    (QuotientGroup.mk u⁻¹ : ℚˣ ⧸ sqSub) = QuotientGroup.mk u := by
  have h : u⁻¹ * u⁻¹ = (u⁻¹) ^ 2 := (sq u⁻¹).symm
  rw [QuotientGroup.eq]
  exact ⟨u, by rw [inv_inv]; simp [sq]⟩

end OMA.P_mo_149815

open OMA.P_mo_149815 OMA.S_mo_149815 in
theorem OMA.solution : type_of% @OMA.S_mo_149815.main := by
  intro G _ d q d₁ d₂
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, inv_eq_self_quot d₁⟩⟩
  · intro hcoc
    have hmul : ∀ σ τ : G,
        (QuotientGroup.mk (d (σ * τ)) : ℚˣ ⧸ sqSub) = QuotientGroup.mk (d σ) * QuotientGroup.mk (d τ) := by
      intro σ τ
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
      have h := hcoc σ τ
      have hi : ((d (σ * τ))⁻¹ * (d σ * d τ)) = (d (σ * τ) * (d σ * d τ)⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [hi]
      exact sqSub.inv_mem h
    have h1 : (QuotientGroup.mk (d 1) : ℚˣ ⧸ sqSub) = 1 := by
      have := hmul 1 1
      rw [mul_one] at this
      exact mul_left_cancel (show (QuotientGroup.mk (d 1) : ℚˣ ⧸ sqSub) * QuotientGroup.mk (d 1) =
        QuotientGroup.mk (d 1) * 1 by rw [← this, mul_one])
    refine ⟨hmul, h1, fun σ => ?_⟩
    have := hmul σ σ⁻¹
    rw [mul_inv_cancel, h1] at this
    have hinv : (QuotientGroup.mk (d σ⁻¹) : ℚˣ ⧸ sqSub) = (QuotientGroup.mk (d σ))⁻¹ :=
      eq_inv_of_mul_eq_one_right this.symm
    rw [hinv, ← QuotientGroup.mk_inv, inv_eq_self_quot]
  · induction q using QuotientGroup.induction_on with
    | H u =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact sq_mem u
  · rintro ⟨v, hv⟩
    have hq : ((v : ℚ) ^ 2) = -1 := by
      have := congr_arg Units.val hv
      simpa using this
    nlinarith [sq_nonneg (v : ℚ)]
  · rintro ⟨v, hv⟩
    have hq : ((v : ℚ) ^ 2) = 2 := by
      have := congr_arg Units.val hv
      simpa using this
    have hirr := irrational_sqrt_two
    refine hirr ⟨|(v : ℚ)|, ?_⟩
    have hv0 : 0 ≤ (|(v : ℚ)| : ℝ) := by positivity
    have hsq : (|(v : ℚ)| : ℝ) ^ 2 = 2 := by
      rw [show (|(v : ℚ)| : ℝ) = |((v : ℚ) : ℝ)| by push_cast; rfl, sq_abs]
      exact_mod_cast hq
    have hv_eq : Real.sqrt 2 = (|(v : ℚ)| : ℝ) :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 2) hv0).mpr hsq.symm
    exact by
      change ((|(v : ℚ)| : ℚ) : ℝ) = Real.sqrt 2
      rw [hv_eq]; push_cast; rfl
  · rintro ⟨v, hv⟩
    have hq : ((v : ℚ) ^ 2) = -2 := by
      have := congr_arg Units.val hv
      simpa using this
    nlinarith [sq_nonneg (v : ℚ)]
  · rw [QuotientGroup.eq]
    have : (d₁ * d₂ ^ 2)⁻¹ * d₁ = (d₂⁻¹) ^ 2 := by group
    rw [this]
    exact sq_mem d₂⁻¹
