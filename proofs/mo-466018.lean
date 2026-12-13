import OMAStatements.S_mo_466018
import Mathlib.NumberTheory.Padics.RingHoms

theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  intro p hp
  refine ⟨PadicInt.maximalIdeal_eq_span_p, ?_⟩
  have hsurj : Function.Surjective (PadicInt.toZMod (p := p)) := fun z =>
    ⟨(z.val : ℤ_[p]), by simp⟩
  have hker : RingHom.ker (PadicInt.toZMod (p := p)) = IsLocalRing.maximalIdeal ℤ_[p] :=
    PadicInt.ker_toZMod
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)⟩
