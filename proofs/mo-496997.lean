import OMAStatements.S_mo_496997
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_496997.main := by
  intro C _ _ M _ ev unit hunit hzero hbip ⟨X, hX⟩ ⟨g, hg⟩
  obtain ⟨i, p, hip⟩ := hbip unit g X
  have h1 : i ≫ 𝟙 (ev (unit + g) X) ≫ p = 𝟙 (ev unit X) := by
    rw [Category.id_comp, hip]
  have h2 : 𝟙 (ev (unit + g) X) = 0 := by rw [hg]; exact hzero X
  rw [h2, Limits.zero_comp, Limits.comp_zero, hunit X] at h1
  exact hX h1.symm
