import OMAStatements.S_mo_402240
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open OMA.S_mo_402240

private lemma householder_eq_reflection {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    householder u = (Submodule.span ℝ {u})ᗮ.reflection.toLinearMap := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u})ᗮ
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  refine LinearMap.ext fun v => ?_
  have hdecomp : v = K.starProjection v + Kᗮ.starProjection v :=
    (Submodule.starProjection_add_starProjection_orthogonal v).symm
  have h1 : K.starProjection v ∈ K := K.starProjection_apply_mem v
  have h2 : Kᗮ.starProjection v ∈ Submodule.span ℝ {u} :=
    (Submodule.orthogonal_orthogonal (K := Submodule.span ℝ {u})).le
      (Kᗮ.starProjection_apply_mem v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h2
  have hinner1 : inner ℝ u (K.starProjection v) = 0 :=
    h1 u (Submodule.subset_span (Set.mem_singleton u))
  have hLHS : householder u v = K.starProjection v - c • u := by
    conv_lhs => rw [hdecomp, ← hc]
    simp only [householder, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, hinner1, zero_add,
      inner_smul_right, huu, mul_one]
    module
  have hRHS : K.reflection v = K.starProjection v - c • u := by
    rw [Submodule.reflection_apply, hc]
    calc 2 • K.starProjection v - v
        = 2 • K.starProjection v - (K.starProjection v + Kᗮ.starProjection v) := by rw [← hdecomp]
      _ = K.starProjection v - Kᗮ.starProjection v := by module
  exact hLHS.trans hRHS.symm

theorem OMA.solution : type_of% @OMA.S_mo_402240.main := by
  intro n u hu
  have href : householder u = (Submodule.span ℝ {u})ᗮ.reflection.toLinearMap :=
    householder_eq_reflection u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    simp [householder, inner_neg_left, smul_neg]
  · intro v
    rw [href]
    exact (Submodule.span ℝ {u})ᗮ.reflection.norm_map v
  · rw [href]
    refine LinearMap.ext fun v => ?_
    exact (Submodule.span ℝ {u})ᗮ.reflection_involutive v
  · rw [href, Submodule.det_reflection, Submodule.orthogonal_orthogonal]
    have hne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu
      exact zero_ne_one hu
    rw [finrank_span_singleton hne, pow_one]
