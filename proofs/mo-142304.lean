import OMAStatements.S_mo_142304
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S hS hEpi B
  refine ⟨?_, ?_⟩
  · intro h₁ h₂ h
    exact (cancel_epi S.g).mp h
  · intro k
    constructor
    · intro hk
      let hc := hS.gIsCokernel
      refine ⟨hc.desc (CokernelCofork.ofπ k hk), ?_⟩
      exact hc.fac (CokernelCofork.ofπ k hk) WalkingParallelPair.one
    · rintro ⟨h, rfl⟩
      rw [← Category.assoc, S.zero, zero_comp]
