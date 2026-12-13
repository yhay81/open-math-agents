import OMAStatements.S_mo_246926
import Mathlib.Tactic.Linarith

open OMA.S_mo_246926

namespace OMA.P_mo_246926

theorem slice_radius_le_dist {G M : Type} [Group G] [MetricSpace M]
    [MulAction G M] [IsIsometricSMul G M]
    (x y : M) (S : Set M) (r : ℝ)
    (hS : IsSlice (G := G) x S)
    (hball : Metric.ball x r ⊆ S)
    (hsing : ∀ g : G, ¬ (MulAction.stabilizer G y ≤ MulAction.stabilizer G (g • x)))
    (g : G) : r ≤ dist (g • x) y := by
  by_contra hlt
  push Not at hlt
  have hdist : dist (g⁻¹ • y) x < r := by
    rw [dist_comm]
    have h1 : dist x (g⁻¹ • y) = dist (g • x) (g • (g⁻¹ • y)) :=
      ((isometry_smul M g).dist_eq x (g⁻¹ • y)).symm
    rw [h1, smul_inv_smul]
    exact hlt
  have hmem : g⁻¹ • y ∈ S := hball hdist
  have hnotle := hsing g
  rw [SetLike.le_def] at hnotle
  push Not at hnotle
  obtain ⟨h, hyh, hnh⟩ := hnotle
  have hfix : (g⁻¹ * h * g) • (g⁻¹ • y) = g⁻¹ • y := by
    rw [mul_assoc, mul_smul, mul_smul, smul_inv_smul]
    have hy : h • y = y := hyh
    rw [hy]
  have hstab : g⁻¹ * h * g ∈ MulAction.stabilizer G x :=
    hS.2.2 (g⁻¹ * h * g) (g⁻¹ • y) hmem (hfix.symm ▸ hmem)
  have hgx : h • (g • x) = g • x := by
    have hx : (g⁻¹ * h * g) • x = x := hstab
    have h2 : g • ((g⁻¹ * h * g) • x) = g • x := congrArg (g • ·) hx
    simpa [mul_assoc, mul_smul] using h2
  exact hnh hgx

end OMA.P_mo_246926

open OMA.P_mo_246926 in
theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  refine ⟨fun {G M} _ _ _ _ x y S r hS hball hsing g =>
    slice_radius_le_dist x y S r hS hball hsing g, ?_⟩
  rintro ⟨ε, hε, hex⟩
  let x : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hx0 : x ≠ 0 := by
    intro h
    have : ε / 2 = 0 := Complex.ofReal_eq_zero.mp h
    linarith
  obtain ⟨S, hS, hball⟩ := hex x hx0
  have hsing : ∀ g : Circle, ¬ (MulAction.stabilizer Circle (0 : ℂ) ≤
      MulAction.stabilizer Circle (g • x)) := by
    intro g hle
    have h0 : (-1 : Circle) ∈ MulAction.stabilizer Circle (0 : ℂ) := by
      change (-1 : Circle) • (0 : ℂ) = 0
      simp
    have hgx : (-1 : Circle) • (g • x) = g • x := hle h0
    have hgx' : -(g • x) = g • x := by
      simpa [Circle.smul_def] using hgx
    have hzero : g • x = 0 := by
      have : (2 : ℂ) * (g • x) = 0 := by
        calc
          (2 : ℂ) * (g • x) = g • x + g • x := by ring
          _ = -(g • x) + g • x := by nth_rw 1 [← hgx']
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hgx_ne : g • x ≠ 0 := by
      rw [Circle.smul_def, smul_eq_mul]
      exact mul_ne_zero (Circle.coe_ne_zero g) hx0
    exact hgx_ne hzero
  have : IsIsometricSMul Circle ℂ :=
    ⟨fun g => Isometry.of_dist_eq fun a b => by
      simp [dist_eq_norm, Circle.smul_def, ← mul_sub, mem_sphere_zero_iff_norm.mp g.2]⟩
  have hle := slice_radius_le_dist (G := Circle) x (0 : ℂ) S ε hS hball hsing 1
  rw [one_smul, dist_zero_right] at hle
  have hnorm : ‖x‖ = ε / 2 := by
    simp [x, abs_of_pos hε]
  rw [hnorm] at hle
  linarith
