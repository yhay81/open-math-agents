import OMAStatements.S_mo_460966

theorem OMA.solution : type_of% @OMA.S_mo_460966.main := by
  intro k G H V W _ _ _ _ _ _ _ q hq ρV ρW
  refine ⟨fun f => ⟨fun hG h v => ?_, fun hH g v => hH (q g) v⟩,
          fun S => ⟨fun hG h v hv => ?_, fun hH g v hv => hH (q g) v hv⟩⟩
  · obtain ⟨g, rfl⟩ := hq h
    exact hG g v
  · obtain ⟨g, rfl⟩ := hq h
    exact hG g v hv
