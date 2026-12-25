import OMAStatements.S_mo_80658

theorem OMA.solution : type_of% @OMA.S_mo_80658.main := by
  intro K _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t; simp
  · intro p q hp hq
    constructor
    · rintro ⟨t, ht⟩
      have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      dsimp only at h1 h2
      rw [← h1, ← h2]; ring
    · intro hdet
      by_cases hp1 : p.1 ≠ 0
      · have hq1 : q.1 ≠ 0 := by
          intro hq1
          rw [hq1, mul_zero] at hdet
          have hq2 : q.2 = 0 := (mul_eq_zero.mp hdet).resolve_left hp1
          exact hq (Prod.ext hq1 hq2)
        refine ⟨(1, Units.mk0 (q.1 * p.1⁻¹) (mul_ne_zero hq1 (inv_ne_zero hp1))), ?_⟩
        ext
        · simp [mul_assoc, inv_mul_cancel₀ hp1]
        · dsimp only
          simp only [inv_one, mul_one, Units.val_mk0]
          calc q.1 * p.1⁻¹ * p.2 = p.1⁻¹ * (p.2 * q.1) := by ring
            _ = p.1⁻¹ * (p.1 * q.2) := by rw [hdet]
            _ = q.2 := by rw [← mul_assoc, inv_mul_cancel₀ hp1, one_mul]
      · push Not at hp1
        have hp2 : p.2 ≠ 0 := fun hp2 => hp (Prod.ext hp1 hp2)
        have hq1 : q.1 = 0 := by
          rw [hp1, zero_mul] at hdet
          exact (mul_eq_zero.mp hdet.symm).resolve_left hp2
        have hq2 : q.2 ≠ 0 := fun hq2 => hq (Prod.ext hq1 hq2)
        refine ⟨(1, Units.mk0 (q.2 * p.2⁻¹) (mul_ne_zero hq2 (inv_ne_zero hp2))), ?_⟩
        ext
        · simp [hp1, hq1]
        · simp [mul_assoc, inv_mul_cancel₀ hp2]
  · intro lam mu
    constructor
    · rintro ⟨t, ht⟩
      have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      simp only [mul_one] at h1
      dsimp only at h2
      rw [h1, one_mul] at h2
      exact h2
    · rintro rfl
      exact ⟨(1, 1), by simp⟩
  · intro p q
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hp1 : p.1 = 0
      · by_cases hp2 : p.2 = 0
        · exact Or.inl (Prod.ext hp1 hp2)
        · exact Or.inr (Prod.ext ((mul_eq_zero.mp h3).resolve_left hp2) ((mul_eq_zero.mp h4).resolve_left hp2))
      · exact Or.inr (Prod.ext ((mul_eq_zero.mp h1).resolve_left hp1) ((mul_eq_zero.mp h2).resolve_left hp1))
    · rintro (rfl | rfl) <;> simp
  · intro lam q
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact Prod.ext (by simpa using h1) (by simpa using h2)
    · rintro rfl; simp
