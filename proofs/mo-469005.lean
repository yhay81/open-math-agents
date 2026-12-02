import OMAStatements.S_mo_469005
import Mathlib

/-!
Proof. `O_K ⊗ O_L` is integral over `ℤ_[p]`, so an element of `K ⊗ L` is integral over it iff it
is integral over `ℤ_[p]` (transitivity, and the tower `ℤ_[p] → O_K ⊗ O_L → K ⊗ L`). The
`ℤ_[p]`-algebra isomorphism `e` and the coordinate projections transport integrality, and an
element of a finite product is integral as soon as every coordinate is (multiply the monic
polynomials of the coordinates).
-/

open scoped TensorProduct

namespace OMA.P469005

open Polynomial

lemma pi_integral {R ι : Type*} [CommRing R] [Fintype ι] {E : ι → Type*}
    [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)] (x : ∀ i, E i)
    (h : ∀ i, IsIntegral R (x i)) : IsIntegral R x := by
  choose p hm hp using h
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ => hm i), ?_⟩
  funext j
  rw [← Polynomial.aeval_def, map_prod, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom R E j) x (p j)
  simp only [Pi.evalAlgHom_apply] at this
  rw [← this, Polynomial.aeval_def]
  exact hp j

end OMA.P469005

open OMA.P469005 OMA.S_mo_469005 in
theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e
  letI := (integerTensorMap p K L).toRingHom.toAlgebra
  intro z
  haveI : Fintype ι := Fintype.ofFinite ι
  have hT : IsScalarTower ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
      (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq fun r => ((integerTensorMap p K L).commutes r).symm
  haveI : Algebra.IsIntegral ℤ_[p]
      (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
    Algebra.IsIntegral.trans (integralClosure ℤ_[p] K)
  let e' := e.toAlgHom.restrictScalars ℤ_[p]
  constructor
  · intro hz i
    have h1 : IsIntegral ℤ_[p] z := isIntegral_trans z hz
    exact ((h1.map e').map (Pi.evalAlgHom ℤ_[p] E i))
  · intro hz
    have h1 : IsIntegral ℤ_[p] (e z) := pi_integral _ hz
    have h2 : IsIntegral ℤ_[p] z := by
      have := h1.map (e.symm.toAlgHom.restrictScalars ℤ_[p])
      simpa using this
    exact h2.tower_top
