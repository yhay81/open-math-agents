import OMAStatements.S_mo_365481
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Instances.Rat

open OMA.S_mo_365481

namespace OMA.P_mo_365481

private def qToC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma dense_range_qToC : Dense (Set.range qToC) := by
  rw [Metric.dense_iff]
  intro z r hr
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨q₁, hq₁⟩ := Metric.dense_iff.1 Rat.denseRange_cast z.re (r / 2) hr2
  obtain ⟨q₂, hq₂⟩ := Metric.dense_iff.1 Rat.denseRange_cast z.im (r / 2) hr2
  rcases hq₁ with ⟨hq₁_ball, ⟨r₁, rfl⟩⟩
  rcases hq₂ with ⟨hq₂_ball, ⟨r₂, rfl⟩⟩
  refine ⟨qToC (r₁, r₂), ?_, ⟨(r₁, r₂), rfl⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq] at *
  have h1 : |(r₁ : ℝ) - z.re| < r / 2 := by simpa [Real.dist_eq] using hq₁_ball
  have h2 : |(r₂ : ℝ) - z.im| < r / 2 := by simpa [Real.dist_eq] using hq₂_ball
  have hdiff : qToC (r₁, r₂) - z =
      (((r₁ : ℝ) - z.re : ℝ) : ℂ) + (((r₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qToC]
  rw [hdiff]
  calc ‖(((r₁ : ℝ) - z.re : ℝ) : ℂ) + (((r₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((r₁ : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((r₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |(r₁ : ℝ) - z.re| + |(r₂ : ℝ) - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < r / 2 + r / 2 := add_lt_add h1 h2
    _ = r := add_halves r

end OMA.P_mo_365481

open OMA.S_mo_365481 OMA.P_mo_365481 in
theorem OMA.solution : type_of% @OMA.S_mo_365481.main := by
  intro E _ _ hnotsep T
  have hx₀_ex : ∃ x₀ : E, x₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton E := ⟨fun a b => by rw [h a, h b]⟩
    exact hnotsep inferInstance
  rcases hx₀_ex with ⟨x₀, hx₀⟩
  let orb : ℕ → E := fun n => (T ^ n) x₀
  let S : Set E := Set.range orb
  let V : Submodule ℂ E := (Submodule.span ℂ S).topologicalClosure
  refine ⟨V, Submodule.isClosed_topologicalClosure _, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : x₀ ∈ V := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp [orb]⟩)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx₀ hmem
  · intro htop
    let evalList : List (ℕ × ℚ × ℚ) → E := fun L =>
      (L.map fun p => qToC p.2 • orb p.1).sum
    let D : Set E := Set.range evalList
    have hD_add : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D := by
      rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩
      exact ⟨L₁ ++ L₂, by simp [evalList]⟩
    have hD_qsmul : ∀ (q : ℚ × ℚ) (x : E), x ∈ D → qToC q • x ∈ D := by
      rintro q _ ⟨L, rfl⟩
      refine ⟨L.map fun p => (p.1, (q.1 * p.2.1 - q.2 * p.2.2, q.1 * p.2.2 + q.2 * p.2.1)), ?_⟩
      induction L with
      | nil => simp [evalList]
      | cons p L ih =>
        simp only [evalList, List.map_cons, List.sum_cons, smul_add] at ih ⊢
        rw [ih]
        congr 1
        rw [smul_smul]
        congr 1
        apply Complex.ext <;> simp [qToC] <;> ring
    have hcl_add : ∀ x ∈ closure D, ∀ y ∈ closure D, x + y ∈ closure D := by
      intro x hx y hy
      have hmem : (x, y) ∈ closure (D ×ˢ D) := by
        rw [closure_prod_eq]
        exact ⟨hx, hy⟩
      have hcont : Continuous fun p : E × E => p.1 + p.2 := continuous_add
      have himg : (fun p : E × E => p.1 + p.2) '' closure (D ×ˢ D) ⊆
          closure ((fun p : E × E => p.1 + p.2) '' (D ×ˢ D)) :=
        image_closure_subset_closure_image hcont
      have hsub : (fun p : E × E => p.1 + p.2) '' (D ×ˢ D) ⊆ D := by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact hD_add a ha b hb
      exact closure_mono hsub (himg ⟨(x, y), hmem, rfl⟩)
    have hcl_smul : ∀ (c : ℂ) (x : E), x ∈ closure D → c • x ∈ closure D := by
      intro c x hx
      have hq_cl : ∀ q : ℚ × ℚ, qToC q • x ∈ closure D := by
        intro q
        have hcont : Continuous fun y : E => qToC q • y := continuous_const_smul (qToC q)
        have himg := image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩
        exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hD_qsmul q y hy) himg
      have hcont_c : Continuous fun z : ℂ => z • x := continuous_id.smul continuous_const
      have hmem_c : c ∈ closure (Set.range qToC) := by
        rw [dense_range_qToC.closure_eq]
        trivial
      have himg := image_closure_subset_closure_image hcont_c ⟨c, hmem_c, rfl⟩
      have hsub : (fun z : ℂ => z • x) '' Set.range qToC ⊆ closure D := by
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact hq_cl q
      have hcl2 := closure_mono hsub himg
      rwa [closure_closure] at hcl2
    let W : Submodule ℂ E :=
      { carrier := closure D
        add_mem' := fun ha hb => hcl_add _ ha _ hb
        zero_mem' := subset_closure ⟨[], rfl⟩
        smul_mem' := fun c _ hx => hcl_smul c _ hx }
    have hS_le : Submodule.span ℂ S ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact subset_closure ⟨[(n, (1, 0))], by simp [evalList, qToC]⟩
    have hV_le : (V : Set E) ⊆ closure D :=
      closure_minimal hS_le isClosed_closure
    have hdense : Dense D := by
      rw [dense_iff_closure_eq]
      apply Set.eq_univ_of_forall
      intro x
      exact hV_le (by rw [htop]; trivial)
    exact hnotsep ⟨⟨D, Set.countable_range _, hdense⟩⟩
  · intro x hx
    have hspan : T '' (Submodule.span ℂ S : Set E) ⊆ (Submodule.span ℂ S : Set E) := by
      rintro _ ⟨y, hy, rfl⟩
      have hle : Submodule.span ℂ S ≤ Submodule.comap T.toLinearMap (Submodule.span ℂ S) := by
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        exact Submodule.subset_span ⟨n + 1, by
          change (T ^ (n + 1)) x₀ = T ((T ^ n) x₀)
          rw [pow_succ']
          rfl⟩
      exact hle hy
    have himg := image_closure_subset_closure_image T.continuous ⟨x, hx, rfl⟩
    exact closure_mono hspan himg
