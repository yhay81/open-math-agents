import OMAStatements.S_mo_392818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392818.main := by
  intro l f g h
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hmax
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨hf, hg, hh⟩
      unfold OMA.S_mo_392818.blowsUp at hf hg hh
      push Not at hf hg hh
      rcases hf with ⟨Mf, hMf⟩
      rcases hg with ⟨Mg, hMg⟩
      rcases hh with ⟨Mh, hMh⟩
      have hbad := hmax (max Mf (max Mg Mh))
      have hev : ∀ᶠ t in l, max (f t) (max (g t) (h t)) < max Mf (max Mg Mh) := by
        filter_upwards [hMf, hMg, hMh] with t htf htg hth
        exact max_lt (lt_of_lt_of_le htf (le_max_left _ _))
          (max_lt (lt_of_lt_of_le htg (le_trans (le_max_left _ _) (le_max_right _ _)))
            (lt_of_lt_of_le hth (le_trans (le_max_right _ _) (le_max_right _ _))))
      rcases Filter.frequently_iff.mp hbad (hev.mono fun t ht ↦ not_le.mpr ht) with ⟨t, h1, h2⟩
      exact h1 h2
    · rintro (hf | hg | hh) M
      · exact (hf M).mono fun t ht ↦ ht.trans (le_max_left _ _)
      · exact (hg M).mono fun t ht ↦ ht.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hh M).mono fun t ht ↦ ht.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro c a b d lam hc hlam hpos
    refine ⟨div_pos hc hpos, ?_⟩
    have hsq : (Real.sqrt lam * d) ^ 2 = lam * d ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlam.le]
    rw [hsq, ← mul_max_of_nonneg _ _ hlam.le, ← mul_max_of_nonneg _ _ hlam.le]
    field_simp [hlam.ne', hpos.ne']
  · intro V _ _ dh
    dsimp only
    refine ⟨fun x y z ↦ by ring, fun x z ↦ by ring, ?_⟩
    constructor
    · intro hT x y z; exact sub_eq_zero.mp (hT x y z)
    · intro hsym x y z; exact sub_eq_zero.mpr (hsym x y z)
