import OMAStatements.S_mo_186534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h2 h3
  have heq : OMA.S_mo_186534.eligible L = Set.Ico 0 (L - 2) ∪ Set.Ioc 1 (L - 1) := by
    ext x
    simp only [OMA.S_mo_186534.eligible, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_union, Set.mem_Ico,
      Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨hy0, hy1⟩, h | h⟩
      · exact Or.inr ⟨by linarith, hx1⟩
      · exact Or.inl ⟨hx0, by linarith⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · exact ⟨⟨hx0, by linarith⟩, L - 1, ⟨by linarith, le_rfl⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hx1⟩, 0, ⟨le_rfl, by linarith⟩, Or.inl (by linarith)⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (L - 2)) (Set.Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [MeasureTheory.measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring
