import OMAStatements.S_mo_464095
import Mathlib

open OMA.S_mo_464095 in
theorem OMA.solution : type_of% @OMA.S_mo_464095.main := by
  intro B E G C _ _ π s hs hinv htrans
  let gOf : E → G := fun x => (htrans (s (π x)) x (hs (π x))).choose
  have hgOf : ∀ x : E, gOf x • s (π x) = x := fun x =>
    (htrans (s (π x)) x (hs (π x))).choose_spec.1
  have hgOf_uniq : ∀ (b : B) (g : G), gOf (g • s b) = g := by
    intro b g
    have hπ : π (g • s b) = b := by rw [hinv, hs]
    have hspec := (htrans (s (π (g • s b))) (g • s b) (hs _)).choose_spec.2 g
    have heq : g • s (π (g • s b)) = g • s b := by rw [hπ]
    exact (hspec heq).symm
  let e : B × G ≃ E :=
    { toFun := fun p => p.2 • s p.1
      invFun := fun x => (π x, gOf x)
      left_inv := fun ⟨b, g⟩ => Prod.ext (by dsimp only; rw [hinv, hs]) (hgOf_uniq b g)
      right_inv := fun x => hgOf x }
  refine ⟨e, fun _ _ => rfl, fun ⟨b, g⟩ => by change π (g • s b) = b; rw [hinv, hs], fun F => ?_⟩
  refine ⟨fun x => F (e.symm x).1 (e.symm x).2, fun b g => ?_, fun H hH => ?_⟩
  · change F (e.symm (e (b, g))).1 (e.symm (e (b, g))).2 = F b g
    rw [e.symm_apply_apply]
  · ext x
    have := hH (e.symm x).1 (e.symm x).2
    simpa [e.apply_symm_apply] using this
