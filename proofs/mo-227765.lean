import OMAStatements.S_mo_227765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227765.main := by
  intro n H V hH hV
  have hHn : 0 < H ^ n := pow_pos hH n
  refine ⟨?_, ?_⟩
  · intro M _ v h hv0 hh0 hhH hcmp hinf_le
    have hV_le : ∀ g, V ≤ v g := by
      intro g
      have hhpow : h g ^ n ≤ H ^ n := pow_le_pow_left₀ (hh0 g) (hhH g) n
      have h1 : H ^ n * V ≤ H ^ n * v g :=
        (hcmp g).trans (mul_le_mul_of_nonneg_right hhpow (hv0 g))
      exact le_of_mul_le_mul_left h1 hHn
    have hbdd : BddBelow (Set.range v) := ⟨V, by rintro _ ⟨g, rfl⟩; exact hV_le g⟩
    have hV_le_inf : V ≤ sInf (Set.range v) :=
      le_csInf (Set.range_nonempty v) (by rintro _ ⟨g, rfl⟩; exact hV_le g)
    have hinf_eq : sInf (Set.range v) = V := le_antisymm hinf_le hV_le_inf
    have hdef : ∀ g, (H ^ n - h g ^ n) * V ≤ H ^ n * (v g - V) := by
      intro g
      have hhpow : h g ^ n ≤ H ^ n := pow_le_pow_left₀ (hh0 g) (hhH g) n
      have hvsub : 0 ≤ v g - V := sub_nonneg.mpr (hV_le g)
      have h1 : (H ^ n - h g ^ n) * V ≤ h g ^ n * (v g - V) := by linarith [hcmp g]
      exact h1.trans (mul_le_mul_of_nonneg_right hhpow hvsub)
    refine ⟨hinf_eq, hdef, ?_, ?_⟩
    · intro ε hε
      let δ := min ε (ε * V / H ^ n)
      have hδ : 0 < δ := lt_min hε (div_pos (mul_pos hε hV) hHn)
      have hlt : sInf (Set.range v) < V + δ := by rw [hinf_eq]; linarith
      obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_lt_of_csInf_lt (Set.range_nonempty v) hlt
      refine ⟨g, by linarith [min_le_left ε (ε * V / H ^ n)], ?_⟩
      have h1 : (H ^ n - h g ^ n) * V < H ^ n * δ :=
        (hdef g).trans_lt (mul_lt_mul_of_pos_left (by linarith) hHn)
      have h2 : H ^ n * δ ≤ ε * V := by
        calc
          H ^ n * δ ≤ H ^ n * (ε * V / H ^ n) :=
            mul_le_mul_of_nonneg_left (min_le_right ε (ε * V / H ^ n)) hHn.le
          _ = ε * V := by field_simp [hHn.ne']
      have h3 : (H ^ n - h g ^ n) * V < ε * V := h1.trans_le h2
      have h4 : H ^ n - h g ^ n < ε := lt_of_mul_lt_mul_right h3 hV.le
      linarith
    · intro hrig g
      rw [hinf_eq]
      refine lt_of_le_of_ne (hV_le g) (fun heq => ?_)
      have h1 : H ^ n * V ≤ h g ^ n * V := by simpa [heq.symm] using hcmp g
      have h2 : H ^ n ≤ h g ^ n := le_of_mul_le_mul_right h1 hV
      have h3 : h g ^ n ≤ H ^ n := pow_le_pow_left₀ (hh0 g) (hhH g) n
      exact hrig g (le_antisymm h3 h2) heq.symm
  · refine ⟨fun t => V + t.1, ?_, fun t => mul_lt_mul_of_pos_left (by linarith [t.2]) hHn⟩
    have hne : (Set.range (fun t : {t : ℝ // 0 < t} => V + t.1)).Nonempty :=
      ⟨V + 1, ⟨⟨1, one_pos⟩, rfl⟩⟩
    have hbdd : BddBelow (Set.range (fun t : {t : ℝ // 0 < t} => V + t.1)) :=
      ⟨V, by rintro _ ⟨t, rfl⟩; linarith [t.2]⟩
    refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨t, rfl⟩; linarith [t.2]))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact (csInf_le hbdd ⟨⟨ε, hε⟩, rfl⟩).trans_eq rfl
