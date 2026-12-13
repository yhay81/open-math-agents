import OMAStatements.S_mo_430184

namespace OMA_Helpers

private def prodRealHomotopyEquiv (X : Type) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv X (X × ℝ) where
  toFun := ⟨fun x => (x, (0 : ℝ)), continuous_id.prodMk continuous_const⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv :=
    ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
       continuous_toFun :=
         (continuous_fst.comp continuous_snd).prodMk
           ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
       map_zero_left := fun ⟨x, r⟩ => by simp
       map_one_left := fun ⟨x, r⟩ => by simp }⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  intro M N _ _ ⟨e⟩
  exact ⟨(prodRealHomotopyEquiv M).trans (e.toHomotopyEquiv.trans (prodRealHomotopyEquiv N).symm)⟩
