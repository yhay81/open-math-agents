import OMAStatements.S_mo_511111

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_511111.main := by
  intro C _ A X m
  constructor
  · intro hm
    refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) ?_ ?_ ?_⟩⟩
    · intro s; simp
    · intro s
      have h : s.fst = s.snd := (cancel_mono m).mp s.condition
      simp [h]
    · intro s l hl _
      simpa using hl
  · intro hpb
    refine ⟨fun {W} f g hfg => ?_⟩
    let s : PullbackCone m m := PullbackCone.mk f g hfg
    have h1 : hpb.isLimit.lift s ≫ 𝟙 A = f := hpb.isLimit.fac s WalkingCospan.left
    have h2 : hpb.isLimit.lift s ≫ 𝟙 A = g := hpb.isLimit.fac s WalkingCospan.right
    exact h1.symm.trans h2
