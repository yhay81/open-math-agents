import OMAStatements.S_mo_323430

open OMA.S_mo_323430

theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro hfg
  obtain ⟨S, hS⟩ := hfg.out
  have hlin : ∀ x : ℕ → ℤ, ∃ c : S → ℤ, (∑ g : S, c g • g.1) = x := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S : Set (ℕ → ℤ)) := by rw [hS]; trivial
    refine AddSubgroup.closure_induction (p := fun y _ => ∃ c : S → ℤ, (∑ g : S, c g • g.1) = y)
      ?_ ?_ ?_ ?_ hx
    · intro g hg
      classical
      refine ⟨fun u => if u = ⟨g, hg⟩ then 1 else 0, ?_⟩
      simp
    · exact ⟨0, by simp⟩
    · rintro y z - - ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    · rintro y - ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      simp [Finset.sum_neg_distrib]
  obtain ⟨e, he⟩ := exists_surjective_nat (S → ℤ)
  let diag : ℕ → ℤ := fun n => (∑ g : S, e n g • g.1) n + 1
  obtain ⟨c, hc⟩ := hlin diag
  obtain ⟨n, hn⟩ := he c
  have hval := congrFun hc n
  rw [← hn] at hval
  dsimp only [diag] at hval
  omega
