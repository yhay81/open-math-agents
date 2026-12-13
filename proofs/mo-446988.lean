import OMAStatements.S_mo_446988

theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  intro G _ _ _ P
  have htrans : ∀ (a x : G), (fun y => a + y) '' connectedComponent x = connectedComponent (a + x) := by
    intro a x
    apply Set.Subset.antisymm
    · have hconn : IsConnected ((fun y => a + y) '' connectedComponent x) :=
        isConnected_connectedComponent.image (fun y => a + y) (continuous_add_left a).continuousOn
      exact hconn.isPreconnected.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
    · intro z hz
      have hconn : IsConnected ((fun y => -a + y) '' connectedComponent (a + x)) :=
        isConnected_connectedComponent.image (fun y => -a + y) (continuous_add_left (-a)).continuousOn
      have hsub : (fun y => -a + y) '' connectedComponent (a + x) ⊆ connectedComponent x :=
        hconn.isPreconnected.subset_connectedComponent ⟨a + x, mem_connectedComponent, by simp⟩
      exact ⟨-a + z, hsub ⟨z, hz, rfl⟩, by simp⟩
  have h0 : (fun x => P + x) '' connectedComponent (0 : G) = connectedComponent P := by
    simpa using htrans P 0
  refine ⟨h0, ?_, ?_⟩
  · rw [h0]
    exact ⟨fun h => by rw [← h]; exact mem_connectedComponent,
      fun hP => (connectedComponent_eq hP).symm⟩
  · constructor
    · intro hall
      have h1 := hall 0
      rw [h0] at h1
      rw [← h1]
      exact mem_connectedComponent
    · intro hP x
      rw [htrans P x]
      have hmem : P + x ∈ connectedComponent x := by
        have h1 := htrans x 0
        have hx0 : x + 0 = x := add_zero x
        rw [hx0] at h1
        rw [← h1]
        refine ⟨P, hP, ?_⟩
        exact add_comm x P
      exact (connectedComponent_eq hmem).symm
