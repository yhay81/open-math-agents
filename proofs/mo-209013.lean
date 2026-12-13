import OMAStatements.S_mo_209013
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

theorem OMA.solution : type_of% @OMA.S_mo_209013.main := by
  intro k _ n d hd f hhom hno p
  have heval0 : MvPolynomial.eval (0 : Fin n → k) f = 0 := by
    rw [MvPolynomial.eval_zero]
    by_contra hcoeff
    have hdeg := hhom hcoeff
    simp at hdeg
    omega
  constructor
  · intro heval
    have hcast0 : p.rep ∘ Fin.castSucc = 0 := hno (p.rep ∘ Fin.castSucc) heval
    have hlast_ne : p.rep (Fin.last n) ≠ 0 := by
      intro hlast
      apply p.rep_nonzero
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j
        exact congrFun hcast0 j
    have hrep_eq : p.rep = p.rep (Fin.last n) • OMA.S_mo_209013.coneVertex k n := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [OMA.S_mo_209013.coneVertex]
      · intro j
        have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
        have hj : p.rep j.castSucc = 0 := congrFun hcast0 j
        simp [OMA.S_mo_209013.coneVertex, hne, hj]
    rw [← Projectivization.mk_rep p]
    change Projectivization.mk k p.rep p.rep_nonzero = Projectivization.mk k (OMA.S_mo_209013.coneVertex k n) _
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (p.rep (Fin.last n)) hlast_ne, hrep_eq.symm⟩
  · rintro rfl
    have hmk : Projectivization.mk k (OMA.S_mo_209013.coneVertexPt k n).rep
        (Projectivization.rep_nonzero _) = OMA.S_mo_209013.coneVertexPt k n :=
      Projectivization.mk_rep _
    change Projectivization.mk k (OMA.S_mo_209013.coneVertexPt k n).rep _ =
        Projectivization.mk k (OMA.S_mo_209013.coneVertex k n) _ at hmk
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have hcomp : (OMA.S_mo_209013.coneVertexPt k n).rep ∘ Fin.castSucc = 0 := by
      funext j
      change (OMA.S_mo_209013.coneVertexPt k n).rep j.castSucc = 0
      rw [← hc]
      have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      simp [OMA.S_mo_209013.coneVertex, hne]
    rw [hcomp]
    exact heval0
