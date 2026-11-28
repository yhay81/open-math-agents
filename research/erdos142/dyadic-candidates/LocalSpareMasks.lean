import Mathlib

/-! Small cyclic masks reserving a full residue class for an arbitrary progression-free set. -/
namespace Erdos142LocalSpareMasks
open Finset

def F₃ : Finset (ZMod 31) := {1,3,4,9,21,25}
def F₄ : Finset (ZMod 7) := {1,2,4}

set_option maxRecDepth 8000 in
theorem three :
    (∀ d : ZMod 31, ∃ x : ZMod 31, x∈F₃ ∧ x+d∈F₃) ∧
    (∀ a d : ZMod 31, (∀ i : ℕ, i<3 → a+(i:ZMod 31)*d∈insert 0 F₃) → d=0) := by
  have cover : ∀ d : ZMod 31, ∃ x : ZMod 31, x∈F₃ ∧ x+d∈F₃ := by decide
  have gap : ∀ a d : ZMod 31, a∈insert 0 F₃ → a+d∈insert 0 F₃ →
      a+2*d∈insert 0 F₃ → d=0 := by decide
  refine ⟨cover,fun a d hall => gap a d ?_ ?_ ?_⟩
  · simpa using hall 0 (by decide)
  · simpa using hall 1 (by decide)
  · simpa using hall 2 (by decide)

theorem four :
    (∀ d : ZMod 7, ∃ x : ZMod 7, x∈F₄ ∧ x+d∈F₄) ∧
    (∀ a d : ZMod 7, (∀ i : ℕ, i<4 → a+(i:ZMod 7)*d∈insert 0 F₄) → d=0) := by
  have cover : ∀ d : ZMod 7, ∃ x : ZMod 7, x∈F₄ ∧ x+d∈F₄ := by decide
  have gap : ∀ a d : ZMod 7, a∈insert 0 F₄ → a+d∈insert 0 F₄ →
      a+2*d∈insert 0 F₄ → a+3*d∈insert 0 F₄ → d=0 := by decide
  refine ⟨cover,fun a d hall => gap a d ?_ ?_ ?_ ?_⟩
  · simpa using hall 0 (by decide)
  · simpa using hall 1 (by decide)
  · simpa using hall 2 (by decide)
  · simpa using hall 3 (by decide)

end Erdos142LocalSpareMasks
