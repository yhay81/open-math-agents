import OMAStatements.S_mo_236043

open OMA.S_mo_236043

theorem OMA.solution : type_of% @OMA.S_mo_236043.main := by
  intro m C
  have hzero : (0 : EuclideanSpace ℝ (Fin m)) ∈ dualCone C := fun x _ => by
    simp
  have hsmul : ∀ y ∈ dualCone C, ∀ r : ℝ, 0 ≤ r → r • y ∈ dualCone C := fun y hy r hr x hx => by
    rw [inner_smul_right]
    exact mul_nonneg hr (hy x hx)
  have hadd : ∀ y ∈ dualCone C, ∀ z ∈ dualCone C, y + z ∈ dualCone C := fun y hy z hz x hx => by
    rw [inner_add_right]
    exact add_nonneg (hy x hx) (hz x hx)
  have hclosed : IsClosed (dualCone C) := by
    have heq : dualCone C = ⋂ x ∈ C, {y : EuclideanSpace ℝ (Fin m) | 0 ≤ inner ℝ x y} := by
      ext y
      simp [dualCone]
    rw [heq]
    refine isClosed_biInter fun x _ => ?_
    exact isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hconv : Convex ℝ (dualCone C) := fun y hy z hz a b ha hb _ =>
    hadd _ (hsmul y hy a ha) _ (hsmul z hz b hb)
  let M : AddSubmonoid (Fin m → ℤ) := {
    carrier := {a : Fin m → ℤ | WithLp.toLp 2 (fun i : Fin m => (a i : ℝ)) ∈ dualCone C}
    zero_mem' := by
      have h0 : WithLp.toLp 2 (fun i : Fin m => (((0 : Fin m → ℤ) i : ℤ) : ℝ)) = 0 := by
        ext i; simp
      change WithLp.toLp 2 (fun i : Fin m => (((0 : Fin m → ℤ) i : ℤ) : ℝ)) ∈ dualCone C
      rw [h0]
      exact hzero
    add_mem' := fun {a b} ha hb => by
      have hsum : WithLp.toLp 2 (fun i : Fin m => (((a + b) i : ℤ) : ℝ)) =
          WithLp.toLp 2 (fun i : Fin m => (a i : ℝ)) +
          WithLp.toLp 2 (fun i : Fin m => (b i : ℝ)) := by
        ext i; simp
      change WithLp.toLp 2 (fun i : Fin m => (((a + b) i : ℤ) : ℝ)) ∈ dualCone C
      rw [hsum]
      exact hadd _ ha _ hb
  }
  exact ⟨hclosed, hconv, hzero, hsmul, hadd, M, fun _ => Iff.rfl⟩
