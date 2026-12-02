import OMAStatements.S_mo_419092

-- Problem: Baire class 1 without a point of continuity on a closed set (MathOverflow 419092)
-- Upstream: formal-conjectures statements/mo-419092.lean (declaration OMA.S_mo_419092.main)
-- X = ℚ, Y = ℕ, f = Encodable.encode (injective). Every subset of ℚ is Gδ (its complement is
-- countable), and f is continuous nowhere: ℚ has no isolated points and ℕ is discrete.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_419092.main := by
  refine ⟨ℚ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    (Encodable.encode : ℚ → ℕ), ?_, Set.univ, Set.univ_nonempty, isClosed_univ, ?_⟩
  · intro U _
    have : IsGδ (((Encodable.encode : ℚ → ℕ) ⁻¹' U)ᶜᶜ)ᶜ := (Set.to_countable _).isGδ_compl
    simpa using this
  · intro x _ hc
    rw [continuousWithinAt_univ] at hc
    have h1 : (Encodable.encode : ℚ → ℕ) ⁻¹' {Encodable.encode x} ∈ 𝓝 x :=
      hc.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
    have h2 : ∀ᶠ y in 𝓝[≠] x, Encodable.encode (y : ℚ) = Encodable.encode x :=
      mem_nhdsWithin_of_mem_nhds h1
    have h3 : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
    obtain ⟨y, hy, hyx⟩ := (h2.and h3).exists
    exact hyx (Encodable.encode_injective hy)
