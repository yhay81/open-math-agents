import OMAStatements.S_mo_228809

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_228809.main := by
  intro F E _ _ _ _ fk φk lam C₁ C₂ h1 h2 hl
  have hC₁ : 0 ≤ C₁ := le_trans (norm_nonneg _) (h1 0)
  have hC₂ : 0 ≤ C₂ := le_trans (norm_nonneg _) (h2 0)
  have bound : ∀ (f : F) (φ : E) (k : ℕ),
      ‖lam k * fk k f * φk k φ‖ ≤ |lam k| * (C₁ * ‖f‖ * (C₂ * ‖φ‖)) := by
    intro f φ k
    rw [norm_mul, norm_mul, Real.norm_eq_abs, mul_assoc]
    gcongr
    · exact ((fk k).le_opNorm f).trans (by gcongr; exact h1 k)
    · exact ((φk k).le_opNorm φ).trans (by gcongr; exact h2 k)
  have hs : ∀ (f : F) (φ : E), Summable (fun k => lam k * fk k f * φk k φ) := fun f φ =>
    Summable.of_norm_bounded (hl.mul_right _) (bound f φ)
  let B : F →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun f φ => ∑' k, lam k * fk k f * φk k φ)
    (fun f f' φ => by
      rw [← (hs f φ).tsum_add (hs f' φ)]
      congr 1; funext k; simp only [map_add]; ring)
    (fun c f φ => by
      rw [smul_eq_mul, ← tsum_mul_left]
      congr 1; funext k; simp only [map_smul, smul_eq_mul]; ring)
    (fun f φ φ' => by
      rw [← (hs f φ).tsum_add (hs f φ')]
      congr 1; funext k; simp only [map_add]; ring)
    (fun c f φ => by
      rw [smul_eq_mul, ← tsum_mul_left]
      congr 1; funext k; simp only [map_smul, smul_eq_mul]; ring)
  have hB : ∀ (f : F) (φ : E), |B f φ| ≤ (∑' k, |lam k|) * C₁ * C₂ * (‖f‖ * ‖φ‖) := by
    intro f φ
    show |∑' k, lam k * fk k f * φk k φ| ≤ _
    rw [← Real.norm_eq_abs]
    calc ‖∑' k, lam k * fk k f * φk k φ‖
        ≤ ∑' k, |lam k| * (C₁ * ‖f‖ * (C₂ * ‖φ‖)) :=
          tsum_of_norm_bounded (hl.mul_right _).hasSum (bound f φ)
      _ = (∑' k, |lam k|) * C₁ * C₂ * (‖f‖ * ‖φ‖) := by
          rw [tsum_mul_right]; ring
  refine ⟨TensorProduct.lift B, fun f φ => ⟨hs f φ, ?_⟩, ?_⟩
  · rw [TensorProduct.lift.tmul]
    rfl
  · intro n f φ
    rw [map_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [TensorProduct.lift.tmul]
    exact hB (f i) (φ i)
