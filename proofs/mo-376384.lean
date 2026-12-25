import OMAStatements.S_mo_376384

theorem OMA.solution : type_of% @OMA.S_mo_376384.main := by
  classical
  intro G R _ _ _ _ φ
  let e : G → (G → ℤ) := fun g => Pi.single g 1
  have hmul : ∀ g h : G, g ≠ h → e g * e h = 0 := by
    intro g h hne
    funext x
    simp only [Pi.mul_apply, Pi.zero_apply, e]
    by_cases hxg : x = g
    · subst hxg; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hxg]
  have hidem : ∀ g : G, φ (e g) = 0 ∨ φ (e g) = 1 := by
    intro g
    have hsq : e g * e g = e g := by
      funext x; simp only [Pi.mul_apply, e]
      by_cases hxg : x = g <;> simp [hxg]
    have hφ : φ (e g) * (φ (e g) - 1) = 0 := by
      have := congrArg φ hsq
      rw [map_mul] at this
      linear_combination this
    rcases mul_eq_zero.mp hφ with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum : ∑ g : G, e g = 1 := by
    funext x
    simp only [Finset.sum_apply, Pi.one_apply, e]
    rw [Finset.sum_eq_single x]
    · simp
    · intro g _ hne; exact Pi.single_eq_of_ne (Ne.symm hne) 1
    · intro hn; exact absurd (Finset.mem_univ x) hn
  have hex : ∃ g : G, φ (e g) = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ g : G, φ (e g) = 0 := fun g => (hidem g).resolve_right (hall g)
    have h1 : (1 : R) = 0 := by
      calc (1 : R) = φ 1 := (map_one φ).symm
        _ = φ (∑ g : G, e g) := by rw [hsum]
        _ = ∑ g : G, φ (e g) := map_sum φ _ _
        _ = 0 := Finset.sum_eq_zero fun g _ => h0 g
    exact one_ne_zero h1
  obtain ⟨g, hg⟩ := hex
  have hother : ∀ h : G, h ≠ g → φ (e h) = 0 := by
    intro h hne
    have hprod : φ (e h) * φ (e g) = 0 := by
      rw [← map_mul, hmul h g hne, map_zero]
    rwa [hg, mul_one] at hprod
  have hval : ∀ f : G → ℤ, φ f = (f g : R) := by
    intro f
    have hf : f = ∑ h : G, (f h : G → ℤ) * e h := by
      funext x
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_def, e]
      rw [Finset.sum_eq_single x]
      · simp
      · intro h _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hn; exact absurd (Finset.mem_univ x) hn
    calc φ f = φ (∑ h : G, (f h : G → ℤ) * e h) := congrArg φ hf
      _ = ∑ h : G, φ ((f h : G → ℤ) * e h) := map_sum φ _ _
      _ = ∑ h : G, (f h : R) * φ (e h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [map_mul, map_intCast]
      _ = (f g : R) * φ (e g) := by
          rw [Finset.sum_eq_single g]
          · intro h _ hne; rw [hother h hne, mul_zero]
          · intro hn; exact absurd (Finset.mem_univ g) hn
      _ = (f g : R) := by rw [hg, mul_one]
  refine ⟨g, hval, fun h hh => ?_⟩
  by_contra hne
  have h01 : (1 : R) = 0 := by
    have := hh (e h)
    have heh : (e h h : R) = 1 := by simp [e]
    rw [hval (e h)] at this
    have heg : (e h g : R) = 0 := by simp [e, Pi.single_eq_of_ne (Ne.symm hne)]
    rw [heg, heh] at this
    exact this.symm
  exact one_ne_zero h01
