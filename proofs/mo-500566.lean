import OMAStatements.S_mo_500566
import Mathlib.Order.Hom.Basic

private lemma wellOrder_iso_unique (α β : Type) [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (e₁ e₂ : α ≃o β) : e₁ = e₂ := by
  ext x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy (e₁ x) (e₂ x) with hlt | heq | hgt
    · let y := e₂.symm (e₁ x)
      have hyx : y < x := by
        have : e₂ y < e₂ x := by simpa [y] using hlt
        exact e₂.lt_iff_lt.mp this
      have hiy : e₁ y = e₂ y := ih y hyx
      have hy_eq : e₁ y = e₁ x := by simpa [y] using hiy
      have hyx' : y = x := e₁.injective hy_eq
      exact absurd hyx' (ne_of_lt hyx)
    · exact heq
    · let y := e₁.symm (e₂ x)
      have hyx : y < x := by
        have : e₁ y < e₁ x := by simpa [y] using hgt
        exact e₁.lt_iff_lt.mp this
      have hiy : e₁ y = e₂ y := ih y hyx
      have hy_eq : e₂ y = e₂ x := by simpa [y] using hiy.symm
      have hyx' : y = x := e₂.injective hy_eq
      exact absurd hyx' (ne_of_lt hyx)

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  refine ⟨wellOrder_iso_unique, ?_⟩
  intro ι α β₁ β₂ _ _ _ _ _ _ f e₁ e₂ hm₁ hm₂
  let φ : β₁ ≃o β₂ :=
    { toEquiv := e₁.symm.trans e₂
      map_rel_iff' := by
        intro a b
        change e₂ (e₁.symm a) ≤ e₂ (e₁.symm b) ↔ a ≤ b
        rw [← hm₂.le_iff_le]
        change f (e₂.symm (e₂ (e₁.symm a))) ≤ f (e₂.symm (e₂ (e₁.symm b))) ↔ a ≤ b
        simp only [Equiv.symm_apply_apply]
        exact hm₁.le_iff_le }
  refine ⟨φ, fun i => ?_, fun ψ _ => wellOrder_iso_unique β₁ β₂ ψ φ⟩
  change e₂ (e₁.symm (e₁ i)) = e₂ i
  simp
