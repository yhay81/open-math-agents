import OMAStatements.S_mo_442381

-- Problem: ℝP² ⊂ ℝP³ does not separate ℝP³ (MathOverflow 442381, disproof)
-- Upstream: statements/mo-442381.lean (OMA.S_mo_442381.main)
-- Credit: @yhay81

namespace OMA.P_mo_442381

open OMA.S_mo_442381

private def chartVec (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  fun i => if h : i.val < 3 then v ⟨i.val, h⟩ else 1

private lemma chartVec_ne_zero (v : Fin 3 → ℝ) : chartVec v ≠ 0 := by
  intro h
  have h3 := congrFun h 3
  simp [chartVec] at h3

private def chart (v : Fin 3 → ℝ) : RP3 :=
  Quotient.mk projSetoid ⟨chartVec v, chartVec_ne_zero v⟩

private lemma continuous_chart : Continuous chart := by
  refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  by_cases hi : i.val < 3
  · simp only [chartVec, dif_pos hi]
    exact continuous_apply (⟨i.val, hi⟩ : Fin 3)
  · simp only [chartVec, dif_neg hi]
    exact continuous_const

private lemma range_chart : Set.range chart = RP2Subᶜ := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩ ⟨x, hx3, hq⟩
    have hrel : projSetoid.r ⟨chartVec v, chartVec_ne_zero v⟩ x := Quotient.exact hq
    rcases hrel with ⟨c, _, hcv⟩
    have h3 := congrFun hcv 3
    simp [chartVec, hx3] at h3
  · intro hp
    induction p using Quotient.inductionOn with
    | h x =>
      have hx3 : x.val 3 ≠ 0 := by
        intro h0
        exact hp ⟨x, h0, rfl⟩
      refine ⟨fun j : Fin 3 => x.val ⟨j.val, by omega⟩ / x.val 3, ?_⟩
      apply Quotient.sound
      refine ⟨(x.val 3)⁻¹, inv_ne_zero hx3, ?_⟩
      funext i
      by_cases hi : i.val < 3
      · simp only [chartVec, dif_pos hi, Pi.smul_apply, smul_eq_mul]
        rw [div_eq_inv_mul]
      · have hi3 : i = 3 := by ext; omega
        subst hi3
        simp only [chartVec, dif_neg hi, Pi.smul_apply, smul_eq_mul]
        exact (inv_mul_cancel₀ hx3).symm

end OMA.P_mo_442381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442381.main) := by
  intro hnot
  apply hnot
  rw [← OMA.P_mo_442381.range_chart]
  exact isConnected_range OMA.P_mo_442381.continuous_chart
