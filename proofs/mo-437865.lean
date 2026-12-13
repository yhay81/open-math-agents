import OMAStatements.S_mo_437865

private lemma card_filter_lt (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter (fun i : Fin N => (i : ℕ) < k)).card = k := by
  have hbij : (Finset.univ.filter (fun i : Fin N => (i : ℕ) < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      refine ⟨⟨m, lt_of_lt_of_le hmk hk⟩, ?_, rfl⟩
      simp [hmk]
  rw [hbij, Finset.card_range]

theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  constructor
  · intro f l r hlr
    have h := Finset.sum_range_add_sum_Ico f hlr
    exact eq_sub_of_add_eq' h
  · intro N f β
    let σ : Equiv.Perm (Fin N) := Tuple.sort β
    have hmono : Monotone (β ∘ σ) := Tuple.monotone_sort β
    refine ⟨σ, hmono, ?_⟩
    intro γ₀
    let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => β (σ j) ≤ γ₀)
    have hiff : ∀ j : Fin N, β (σ j) ≤ γ₀ ↔ (j : ℕ) < S.card := by
      intro j
      constructor
      · intro hj
        have hsub : Finset.univ.filter (fun i : Fin N => (i : ℕ) < (j : ℕ) + 1) ⊆ S := by
          intro i hi
          have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_trans (hmono hij) hj⟩
        have hcard : (j : ℕ) + 1 ≤ S.card := by
          rw [← card_filter_lt N ((j : ℕ) + 1) (Nat.succ_le_of_lt j.isLt)]
          exact Finset.card_le_card hsub
        exact Nat.lt_of_succ_le hcard
      · intro hj
        by_contra hnot
        have hsub : S ⊆ Finset.univ.filter (fun i : Fin N => (i : ℕ) < (j : ℕ)) := by
          intro i hi
          have hle : β (σ i) ≤ γ₀ := (Finset.mem_filter.mp hi).2
          have hilt : i < j := by
            by_contra hge
            have hjle : j ≤ i := le_of_not_gt hge
            exact hnot (le_trans (hmono hjle) hle)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩
        have hcard : S.card ≤ (j : ℕ) := by
          rw [← card_filter_lt N (j : ℕ) (le_of_lt j.isLt)]
          exact Finset.card_le_card hsub
        omega
    refine ⟨S.card, ?_, hiff, ?_⟩
    · calc
        S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
        _ = N := Fintype.card_fin N
    · have hS : S = Finset.univ.filter (fun j : Fin N => (j : ℕ) < S.card) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hm : j ∈ S ↔ β (σ j) ≤ γ₀ := by simp [S]
        exact hm.trans (hiff j)
      rw [← hS]
      symm
      refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h
        exact σ.injective h
      · intro i hi
        refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩
      · intro j _
        rfl
