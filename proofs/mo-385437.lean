import OMAStatements.S_mo_385437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385437.main := by
  intro X I K _ s a h k hk ha hh hsep x y
  constructor
  · rintro ⟨c, hc, _, hch⟩
    by_cases hsx : s x = 0
    · by_cases hsy : s y = 0
      · exact Or.inr ⟨hsx, hsy⟩
      · obtain ⟨i, hi⟩ := hh y
        have hi' := hch i
        simp only [hsx, zero_pow hk.ne', zero_mul] at hi'
        exact absurd hi'.symm (mul_ne_zero hc (mul_ne_zero (pow_ne_zero k hsy) hi))
    · have hsy : s y ≠ 0 := by
        intro hsy
        obtain ⟨i, hi⟩ := hh x
        have hi' := hch i
        simp only [hsy, zero_pow hk.ne', zero_mul, mul_zero] at hi'
        exact absurd hi' (mul_ne_zero (pow_ne_zero k hsx) hi)
      left
      refine hsep x y (c * s y ^ k / s x ^ k)
        (div_ne_zero (mul_ne_zero hc (pow_ne_zero k hsy)) (pow_ne_zero k hsx)) (fun i => ?_)
      have hxp : s x ^ k ≠ 0 := pow_ne_zero k hsx
      have hi' := hch i
      field_simp [hxp]
      linear_combination hi'
  · rintro (rfl | ⟨hsx, hsy⟩)
    · exact ⟨1, one_ne_zero, by simp, fun i => by simp⟩
    · have hax : a x ≠ 0 := ha x hsx
      have hay : a y ≠ 0 := ha y hsy
      exact ⟨a x / a y, div_ne_zero hax hay, by field_simp [hay],
        fun i => by simp [hsx, hsy, zero_pow hk.ne']⟩
