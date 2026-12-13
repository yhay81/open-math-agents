import OMAStatements.S_mo_449424

open OMA.S_mo_449424

theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y x' y'
    refine ⟨?_, ?_, ?_⟩
    · simp only [crossRatio, mul_comm]
    · simp only [crossRatio, dist_comm x' x, dist_comm y' y, dist_comm x' y, dist_comm y' x, mul_comm]
    · simp only [crossRatio, inv_div]
  · intro x y x' y' z' hxy' hyy'
    simp only [crossRatio]
    have h1 : dist x y' ≠ 0 := dist_ne_zero.mpr hxy'
    have h2 : dist y y' ≠ 0 := dist_ne_zero.mpr hyy'
    calc (dist x x' * dist y y') / (dist x y' * dist y x') *
          ((dist x y' * dist y z') / (dist x z' * dist y y'))
        = (dist x x' * dist y z' * (dist x y' * dist y y')) /
          (dist x z' * dist y x' * (dist x y' * dist y y')) := by ring
      _ = (dist x x' * dist y z') / (dist x z' * dist y x') :=
          mul_div_mul_right _ _ (mul_ne_zero h1 h2)
  · intro f c hc hf x y x' y'
    simp only [crossRatio, hf]
    have hc2 : c * c ≠ 0 := mul_ne_zero hc.ne' hc.ne'
    calc (c * dist x x' * (c * dist y y')) / (c * dist x y' * (c * dist y x'))
        = (dist x x' * dist y y' * (c * c)) / (dist x y' * dist y x' * (c * c)) := by ring
      _ = (dist x x' * dist y y') / (dist x y' * dist y x') :=
          mul_div_mul_right _ _ hc2
