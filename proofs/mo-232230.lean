import OMAStatements.S_mo_232230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232230.main := by
  intro R _ _ x y a hx hreg hax hay
  rcases hax with ⟨u, hu⟩
  rcases hay with ⟨v, hv⟩
  have hdiv : x ∣ y * u := by
    refine ⟨v, ?_⟩
    rw [hu, hv]; ring
  rcases hreg u hdiv with ⟨w, hw⟩
  have hmul : x * 1 = x * (a * w) := by
    calc
      x * 1 = x := mul_one x
      _ = a * u := hu
      _ = a * (x * w) := by rw [hw]
      _ = x * (a * w) := by ring
  have haw : a * w = 1 := (mul_left_cancel₀ hx hmul).symm
  exact isUnit_iff_exists_inv.mpr ⟨w, haw⟩
