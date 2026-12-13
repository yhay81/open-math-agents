import OMAStatements.S_mo_429024
import Mathlib.Analysis.InnerProductSpace.Basic

theorem OMA.solution : type_of% @OMA.S_mo_429024.main := by
  intro H _ _ m X Xstar hadj
  dsimp only
  have hquad : ∀ u v : H,
      inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) v =
        ∑ i : Fin m, inner ℝ (X i u) (X i v) := by
    intro u v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← hadj i v (X i u), real_inner_comm]
  have hsymm : ∀ u v : H,
      inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) v =
        inner ℝ u ((∑ i : Fin m, (Xstar i).comp (X i)) v) := by
    intro u v
    rw [hquad u v, real_inner_comm, hquad v u]
    refine Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have hpos : ∀ u : H,
      inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) u =
          ∑ i : Fin m, ‖X i u‖ ^ 2 ∧
        0 ≤ inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) u := by
    intro u
    have heq : inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) u =
        ∑ i : Fin m, ‖X i u‖ ^ 2 := by
      rw [hquad u u]
      refine Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq (X i u)
    refine ⟨heq, ?_⟩
    rw [heq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨hsymm, hpos, ?_⟩
  intro lam u hu hLu
  have h0 : 0 ≤ inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) u := (hpos u).2
  rw [hLu, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h0
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact nonneg_of_mul_nonneg_left h0 hnorm_pos
