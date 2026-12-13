import OMAStatements.S_mo_473987

/-!
# Proof of finite-locus openness/density and extremally disconnected characterization

For (1), `OnePoint.isOpen_range_coe` gives openness of `f ⁻¹' range (↑)`, and
`OnePoint.isClosed_infty` gives that `S = f ⁻¹' {∞}` is closed, so `interior S = ∅` implies
`closure Sᶜ = (interior S)ᶜ = univ`. For (2), if `X` is extremally disconnected and `U, V` are
disjoint open sets, then `closure U` is open and disjoint from `V`, hence disjoint from
`closure V`; conversely, applying the disjoint-closure condition to `U` and `(closure U)ᶜ`
shows `(closure U)ᶜ` is closed, so `closure U` is open.
-/

theorem OMA.solution : type_of% @OMA.S_mo_473987.main := by
  constructor
  · intro X _ f hf hnwd
    have hopen : IsOpen (f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ)) :=
      OnePoint.isOpen_range_coe.preimage hf
    have hcompl : (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ)))ᶜ =
        f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
      cases hfx : f x with
      | infty =>
        change (OnePoint.infty ≠ OnePoint.infty) ↔ ∃ y : ℂ, (y : OnePoint ℂ) = OnePoint.infty
        simp
      | coe z =>
        change ((z : OnePoint ℂ) ≠ OnePoint.infty) ↔ ∃ y : ℂ, (y : OnePoint ℂ) = (z : OnePoint ℂ)
        exact ⟨fun _ => ⟨z, rfl⟩, fun _ => OnePoint.coe_ne_infty z⟩
    have hclosed : IsClosed (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ))) :=
      OnePoint.isClosed_infty.preimage hf
    rw [hclosed.closure_eq] at hnwd
    have hdense : Dense (f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ)) := by
      rw [dense_iff_closure_eq, ← hcompl, closure_compl, hnwd, Set.compl_empty]
    exact ⟨hopen, hdense⟩
  · intro X _
    constructor
    · intro hED U V hU hV hdisj
      have hsub1 : closure U ⊆ Vᶜ :=
        closure_minimal (Set.disjoint_left.mp hdisj) hV.isClosed_compl
      have hopen_clU : IsOpen (closure U) := hED.open_closure U hU
      have hsub2 : V ⊆ (closure U)ᶜ := by
        intro x hxV hxU
        exact hsub1 hxU hxV
      have hsub3 : closure V ⊆ (closure U)ᶜ :=
        closure_minimal hsub2 hopen_clU.isClosed_compl
      exact Set.disjoint_right.mpr fun x hxV hxU => hsub3 hxV hxU
    · intro h
      refine ⟨fun U hU => ?_⟩
      let V : Set X := (closure U)ᶜ
      have hV_open : IsOpen V := isClosed_closure.isOpen_compl
      have hdisjUV : Disjoint U V :=
        Set.disjoint_left.mpr fun x hxU hxV => hxV (subset_closure hxU)
      have hdisjCl : Disjoint (closure U) (closure V) := h U V hU hV_open hdisjUV
      have hclV_sub : closure V ⊆ V :=
        Set.disjoint_right.mp hdisjCl
      have hV_closed : IsClosed V :=
        closure_subset_iff_isClosed.mp hclV_sub
      have heq : closure U = Vᶜ := by simp [V]
      rw [heq]
      exact hV_closed.isOpen_compl
