import OMAStatements.S_mo_54665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_54665.main := by
  intro D A _ _ _ irr ind hind I
  simp_rw [hind, Finset.smul_sum]
  symm
  calc
    ∑ J ∈ Finset.univ.filter (fun J : Finset D => I ⊆ J),
        ∑ K ∈ Finset.univ.filter (fun K : Finset D => J ⊆ K),
          ((-1 : ℤ) ^ (J \ I).card) • irr K
        = ∑ J ∈ Finset.univ.filter (fun J : Finset D => I ⊆ J),
            ∑ K ∈ Finset.univ.filter (fun K : Finset D => I ⊆ K),
              if J ⊆ K then ((-1 : ℤ) ^ (J \ I).card) • irr K else 0 := by
          refine Finset.sum_congr rfl fun J hJ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext K
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
          exact ⟨fun h => ⟨hJ.trans h, h⟩, fun h => h.2⟩
    _ = ∑ K ∈ Finset.univ.filter (fun K : Finset D => I ⊆ K),
          ∑ J ∈ Finset.univ.filter (fun J : Finset D => I ⊆ J ∧ J ⊆ K),
            ((-1 : ℤ) ^ (J \ I).card) • irr K := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext J
          simp
    _ = ∑ K ∈ Finset.univ.filter (fun K : Finset D => I ⊆ K),
          (∑ J ∈ Finset.univ.filter (fun J : Finset D => I ⊆ J ∧ J ⊆ K),
            (-1 : ℤ) ^ (J \ I).card) • irr K := by
          refine Finset.sum_congr rfl fun K _ => (Finset.sum_smul ..).symm
    _ = ∑ K ∈ Finset.univ.filter (fun K : Finset D => I ⊆ K),
          (if K = I then (1 : ℤ) else 0) • irr K := by
          refine Finset.sum_congr rfl fun K hK => ?_
          have hIK : I ⊆ K := (Finset.mem_filter.mp hK).2
          congr 1
          have hbij : ∑ J ∈ Finset.univ.filter (fun J : Finset D => I ⊆ J ∧ J ⊆ K),
              (-1 : ℤ) ^ (J \ I).card = ∑ S ∈ (K \ I).powerset, (-1 : ℤ) ^ S.card := by
            refine Finset.sum_nbij (fun J => J \ I) ?_ ?_ ?_ ?_
            · intro J hJ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hJ ⊢
              exact Finset.sdiff_subset_sdiff hJ.2 Finset.Subset.rfl
            · intro J₁ hJ₁ J₂ hJ₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
              have := congrArg (fun S => S ∪ I) heq
              simpa [Finset.sdiff_union_of_subset hJ₁.1, Finset.sdiff_union_of_subset hJ₂.1] using this
            · intro S hS
              simp only [Finset.mem_coe, Finset.mem_powerset] at hS
              refine ⟨S ∪ I, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Finset.subset_union_right,
                  Finset.union_subset (hS.trans Finset.sdiff_subset) hIK⟩
              · ext x
                simp only [Finset.mem_sdiff, Finset.mem_union]
                exact ⟨fun ⟨hx, hnI⟩ => hx.resolve_right hnI,
                  fun hx => ⟨Or.inl hx, (Finset.mem_sdiff.mp (hS hx)).2⟩⟩
            · intro J _; rfl
          rw [hbij]
          by_cases he : K = I
          · subst he; simp
          · rw [if_neg he]
            have hne : (K \ I).Nonempty := Finset.sdiff_nonempty.mpr fun h => he (Finset.Subset.antisymm h hIK)
            obtain ⟨x, hx⟩ := hne
            have hins : K \ I = insert x ((K \ I).erase x) := (Finset.insert_erase hx).symm
            rw [hins, Finset.powerset_insert, Finset.sum_union]
            · rw [Finset.sum_image]
              · rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun T hT => ?_
                have hnot : x ∉ T := fun h =>
                  Finset.notMem_erase x (K \ I) (Finset.mem_powerset.mp hT h)
                rw [Finset.card_insert_of_notMem hnot, pow_succ]
                ring
              · intro T₁ hT₁ T₂ hT₂ heq
                have h1 : x ∉ T₁ := fun h =>
                  Finset.notMem_erase x (K \ I) (Finset.mem_powerset.mp hT₁ h)
                have h2 : x ∉ T₂ := fun h =>
                  Finset.notMem_erase x (K \ I) (Finset.mem_powerset.mp hT₂ h)
                simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase x) heq
            · rw [Finset.disjoint_left]
              intro T hT1 hT2
              obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
              exact Finset.notMem_erase x (K \ I) (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x T'))
    _ = irr I := by
          simp [Finset.sum_ite_eq']
