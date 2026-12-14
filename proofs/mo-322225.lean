import OMAStatements.S_mo_322225
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

private lemma exists_not_mem_two_subspaces {k : ℕ} (W₁ W₂ : Submodule ℝ (Fin k → ℝ))
    (h₁ : W₁ ≠ ⊤) (h₂ : W₂ ≠ ⊤) : ∃ w : Fin k → ℝ, w ∉ W₁ ∧ w ∉ W₂ := by
  have ⟨u, hu⟩ : ∃ u, u ∉ W₁ := by
    by_contra h
    push Not at h
    exact h₁ (eq_top_iff.mpr fun x _ => h x)
  have ⟨v, hv⟩ : ∃ v, v ∉ W₂ := by
    by_contra h
    push Not at h
    exact h₂ (eq_top_iff.mpr fun x _ => h x)
  by_cases hu2 : u ∉ W₂
  · exact ⟨u, hu, hu2⟩
  · push Not at hu2
    by_cases hv1 : v ∉ W₁
    · exact ⟨v, hv1, hv⟩
    · push Not at hv1
      refine ⟨u + v, ?_, ?_⟩
      · intro h
        exact hu (by simpa using W₁.sub_mem h hv1)
      · intro h
        exact hv (by simpa using W₂.sub_mem h hu2)

private lemma joinedIn_segment_compl {k : ℕ} {V : Submodule ℝ (Fin k → ℝ)}
    {x w : Fin k → ℝ} (hx : x ∉ V) (hw : w ∉ V ⊔ Submodule.span ℝ ({x} : Set (Fin k → ℝ))) :
    JoinedIn (V : Set (Fin k → ℝ))ᶜ x w := by
  refine ⟨{
    toFun := fun t => (1 - (t : ℝ)) • x + (t : ℝ) • w
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp
  }, fun t ht => ?_⟩
  change (1 - (t : ℝ)) • x + (t : ℝ) • w ∈ V at ht
  by_cases ht0 : (t : ℝ) = 0
  · simp [ht0] at ht
    exact hx ht
  · apply hw
    have hmem : (t : ℝ)⁻¹ • ((1 - (t : ℝ)) • x + (t : ℝ) • w) -
        ((t : ℝ)⁻¹ * (1 - (t : ℝ))) • x ∈ V ⊔ Submodule.span ℝ ({x} : Set (Fin k → ℝ)) := by
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.mem_sup_left (V.smul_mem _ ht)
      · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have heq : (t : ℝ)⁻¹ • ((1 - (t : ℝ)) • x + (t : ℝ) • w) -
        ((t : ℝ)⁻¹ * (1 - (t : ℝ))) • x = w := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp [ht0]
      ring
    rwa [heq] at hmem

theorem OMA.solution : type_of% @OMA.S_mo_322225.main := by
  intro k
  refine ⟨?_, ?_⟩
  · intro φ hφ hconn
    have hcont : Continuous φ := φ.continuous_of_finiteDimensional
    have hne : ∃ v : Fin k → ℝ, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hne
    let U : Set (Fin k → ℝ) := {x | 0 < φ x}
    let W : Set (Fin k → ℝ) := {x | φ x < 0}
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont
    have hW_open : IsOpen W := isOpen_lt hcont continuous_const
    have hsub : {x : Fin k → ℝ | φ x ≠ 0} ⊆ U ∪ W := by
      intro x hx
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hU_ne : ({x : Fin k → ℝ | φ x ≠ 0} ∩ U).Nonempty := by
      rcases lt_or_gt_of_ne hv with h | h
      · refine ⟨-v, ?_, ?_⟩
        · simp [ne_of_gt (neg_pos.mpr h)]
        · simp [U, h]
      · exact ⟨v, hv, h⟩
    have hW_ne : ({x : Fin k → ℝ | φ x ≠ 0} ∩ W).Nonempty := by
      rcases lt_or_gt_of_ne hv with h | h
      · exact ⟨v, hv, h⟩
      · refine ⟨-v, ?_, ?_⟩
        · simp [ne_of_lt (neg_lt_zero.mpr h)]
        · simp [W, h]
    obtain ⟨x, -, hxU, hxW⟩ := hconn.2 U W hU_open hW_open hsub hU_ne hW_ne
    change 0 < φ x at hxU
    change φ x < 0 at hxW
    exact lt_asymm hxU hxW
  · intro V hcodim
    have htop_dim : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    have hV_ne_top : V ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ V = k := by
        rw [htop, finrank_top, htop_dim]
      omega
    have ⟨x₀, hx₀⟩ : ∃ x₀ : Fin k → ℝ, x₀ ∉ V := by
      by_contra h
      push Not at h
      exact hV_ne_top (eq_top_iff.mpr fun x _ => h x)
    refine ⟨x₀, hx₀, fun y hy => ?_⟩
    have hne_top : ∀ z : Fin k → ℝ,
        V ⊔ Submodule.span ℝ ({z} : Set (Fin k → ℝ)) ≠ ⊤ := by
      intro z htop
      have hle : Module.finrank ℝ ↥(V ⊔ Submodule.span ℝ ({z} : Set (Fin k → ℝ))) ≤
          Module.finrank ℝ V + Module.finrank ℝ ↥(Submodule.span ℝ ({z} : Set (Fin k → ℝ))) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ ({z} : Set (Fin k → ℝ)))
        omega
      have hspan : Module.finrank ℝ ↥(Submodule.span ℝ ({z} : Set (Fin k → ℝ))) ≤ 1 := by
        by_cases hz : z = 0
        · subst hz
          rw [Submodule.span_zero_singleton, finrank_bot]
          exact Nat.zero_le 1
        · rw [finrank_span_singleton hz]
      rw [htop, finrank_top, htop_dim] at hle
      omega
    obtain ⟨w, hw1, hw2⟩ := exists_not_mem_two_subspaces _ _ (hne_top x₀) (hne_top y)
    exact (joinedIn_segment_compl hx₀ hw1).trans (joinedIn_segment_compl hy hw2).symm
