import OMAStatements.S_mo_456892

/-!
# Proof of the basis characterization of generated filters

Membership `U ∈ Filter.generate ℬ` is characterized by structural induction on
`Filter.GenerateSets ℬ U`: the base case is immediate, `univ` uses nonemptiness of `ℬ`,
`superset` uses transitivity of `⊆`, and `inter` uses closure of `ℬ` under binary
intersections. Non-triviality (`NeBot`) then reduces to `∅ ∉ Filter.generate ℬ`, which is
equivalent to `∅ ∉ ℬ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456892.main := by
  intro S ℬ hne hinter
  have hmem : ∀ U : Set S, U ∈ Filter.generate ℬ ↔ ∃ B ∈ ℬ, B ⊆ U := by
    intro U
    constructor
    · intro hU
      induction hU with
      | basic h => exact ⟨_, h, Set.Subset.rfl⟩
      | univ =>
        obtain ⟨B, hB⟩ := hne
        exact ⟨B, hB, Set.subset_univ B⟩
      | superset _ hsub ih =>
        obtain ⟨B, hB, hBsub⟩ := ih
        exact ⟨B, hB, hBsub.trans hsub⟩
      | inter _ _ ih₁ ih₂ =>
        obtain ⟨B₁, hB₁, h1⟩ := ih₁
        obtain ⟨B₂, hB₂, h2⟩ := ih₂
        exact ⟨B₁ ∩ B₂, hinter B₁ hB₁ B₂ hB₂, Set.inter_subset_inter h1 h2⟩
    · rintro ⟨B, hB, hBU⟩
      exact Filter.GenerateSets.superset (Filter.GenerateSets.basic hB) hBU
  refine ⟨hmem, ?_⟩
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, hmem ∅]
  constructor
  · intro h hEmpty
    exact h ⟨∅, hEmpty, Set.Subset.rfl⟩
  · rintro h ⟨B, hB, hBsub⟩
    have hBeq : B = ∅ := Set.subset_empty_iff.mp hBsub
    subst hBeq
    exact h hB
