import OMAStatements.S_mo_172386

open CategoryTheory Limits

namespace OMA_Helpers

open OMA.S_mo_172386

lemma diag_factor {C : Type} [Category C] [HasBinaryProducts C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) :
    relDiag f ≫ pbToProd f = absDiag X := by
  apply prod.hom_ext
  · simp [relDiag, pbToProd, absDiag, prod.lift_fst, pullback.lift_fst]
  · simp [relDiag, pbToProd, absDiag, prod.lift_snd, pullback.lift_snd]

lemma pbToProd_isPullback {C : Type} [Category C] [HasBinaryProducts C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) :
    IsPullback (pbToProd f) (pullback.fst f f ≫ f) (prod.map f f) (absDiag Y) := by
  have hcomm : pbToProd f ≫ prod.map f f = (pullback.fst f f ≫ f) ≫ absDiag Y := by
    apply prod.hom_ext
    · simp [pbToProd, absDiag, prod.lift_fst]
    · simp [pbToProd, absDiag, prod.lift_snd, pullback.condition]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s => pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd) (by
      have h1 : (s.fst ≫ prod.fst) ≫ f = s.snd := by
        have := congrArg (fun k => k ≫ prod.fst) s.condition
        simpa [absDiag, Category.assoc, prod.lift_fst] using this
      have h2 : (s.fst ≫ prod.snd) ≫ f = s.snd := by
        have := congrArg (fun k => k ≫ prod.snd) s.condition
        simpa [absDiag, Category.assoc, prod.lift_snd] using this
      exact h1.trans h2.symm))
    (fun s => by
      apply prod.hom_ext
      · simp [pbToProd, prod.lift_fst, pullback.lift_fst]
      · simp [pbToProd, prod.lift_snd, pullback.lift_snd])
    (fun s => by
      rw [← Category.assoc, pullback.lift_fst]
      have := congrArg (fun k => k ≫ prod.fst) s.condition
      simpa [absDiag, Category.assoc, prod.lift_fst] using this)
    (fun s m hm1 _ => by
      apply pullback.hom_ext
      · have := congrArg (fun k => k ≫ prod.fst) hm1
        simpa [pbToProd, Category.assoc, prod.lift_fst, pullback.lift_fst] using this
      · have := congrArg (fun k => k ≫ prod.snd) hm1
        simpa [pbToProd, Category.assoc, prod.lift_snd, pullback.lift_snd] using this)⟩⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_172386 in
theorem OMA.solution : type_of% @OMA.S_mo_172386.main := by
  intro C _ _ _ X Y f
  have hfac := diag_factor f
  have hpb := pbToProd_isPullback f
  refine ⟨hfac, hpb, ?_⟩
  intro P hcomp hbase hY hrel
  rw [← hfac]
  exact hcomp (relDiag f) (pbToProd f) hrel (hbase hpb hY)
