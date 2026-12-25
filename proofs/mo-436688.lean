import OMAStatements.S_mo_436688
import Mathlib

open OMA.S_mo_436688

theorem OMA.solution : type_of% @OMA.S_mo_436688.main := by
  intro R M N _ _ _ _ _ d1 d2 e1 e2 f hcomm h1 h2
  have hc : ∀ x : M, d1 (d2 x) = d2 (d1 x) := fun x => LinearMap.congr_fun hcomm x
  have hf1 : ∀ x : M, f (d1 x) = e1 (f x) := fun x => LinearMap.congr_fun h1 x
  have hf2 : ∀ x : M, f (d2 x) = e2 (f x) := fun x => LinearMap.congr_fun h2 x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [dr1, dr0, hc x]
  · ext x; simp [sp1, sp0, hc x]
  · ext x <;> simp [phi1, psi1]
  · ext x <;> simp [phi1, psi1]
  · ext x <;> simp [phi1, dr0, sp0]
  · ext x <;> simp [sp1, phi1, dr1]
  · ext x <;> simp [phi1, hf1, hf2]
