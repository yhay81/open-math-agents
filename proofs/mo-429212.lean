import OMAStatements.S_mo_429212

open unitInterval OMA.S_mo_429212

theorem OMA.solution : type_of% @OMA.S_mo_429212.main := by
  intro B F _ _ p
  refine ⟨?_, ?_⟩
  · refine ⟨{
      toFun := fun x => (x.1.1, x.1.2.2)
      invFun := fun y => ⟨(y.1, (y.1 0, y.2)), rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact x.2
          · rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_fst.prodMk ?_
        have hev : Continuous (fun y : C(I, B) × F => y.1 0) :=
          continuous_eval.comp (continuous_fst.prodMk continuous_const)
        exact hev.prodMk continuous_snd }⟩
  · let uncurried : C(Cocyl p × I, B × F) :=
      ⟨fun z => (z.1.1.1 z.2, z.1.1.2.2), by
        have h1 : Continuous (fun z : Cocyl p × I => z.1.1.1 z.2) :=
          continuous_eval.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              continuous_snd)
        have h2 : Continuous (fun z : Cocyl p × I => z.1.1.2.2) :=
          continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
        exact h1.prodMk h2⟩
    let lam : C(Cocyl p, C(I, B × F)) := ContinuousMap.curry uncurried
    refine ⟨lam, ⟨fun _ _ => rfl, fun x => ?_⟩, fun _ _ _ _ => rfl⟩
    change (x.1.1 0, x.1.2.2) = x.1.2
    apply Prod.ext
    · exact x.2
    · rfl
