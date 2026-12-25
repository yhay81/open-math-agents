import OMAStatements.S_mo_470808
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_470808.main := by
  constructor
  · intro X Y Z f g
    refine ⟨FundamentalGroupoid.fundamentalGroupoidFunctor.map_id X,
      FundamentalGroupoid.fundamentalGroupoidFunctor.map_comp f g,
      fun _ _ γ => inferInstance⟩
  · intro G _ f
    refine ⟨{
      toFun := fun z => z • f 1
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b
    }, ?_, ?_⟩
    · intro n
      change (n : ℤ) • f 1 = f n
      rw [natCast_zsmul]
      exact (map_nsmul f n 1).symm.trans (by simp)
    · intro g hg
      apply AddMonoidHom.ext
      intro z
      change g z = z • f 1
      have h1 : g 1 = f 1 := by simpa using hg 1
      calc g z = g (z • 1) := by simp
        _ = z • g 1 := map_zsmul g z 1
        _ = z • f 1 := by rw [h1]
