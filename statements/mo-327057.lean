import Mathlib

/-!
# Finite Models of PA^top: Discrete Bounded Induction, Least Element, and Relational Arithmetic

Source: https://mathoverflow.net/q/327057 (question body and comments).

The question asks whether `PA^top` (Peano Arithmetic with a largest element
`N`, addition and multiplication treated as ternary predicates, and full
induction) is finitely axiomatizable, and comments discuss its axioms (`≤` is a
discrete linear order with a maximum, minimum follows from induction, ternary
`Add(x, y, z)` and `Mul(x, y, z)`).

We formalize the exact finite-model axioms of `PA^top` on `Fin (N + 1)`
(for any `N : ℕ`):
1. Bounded discrete linear order with minimum `0` and maximum `Fin.last N`,
   plus discrete successor property: for every `x : Fin (N + 1)`, if
   `x ≠ Fin.last N` then `∃ y, x < y ∧ ∀ z, x < z → y ≤ z` (immediate successor).
2. Bounded induction and least-element principle:
   - `P 0 → (∀ k : Fin N, P k.castSucc → P k.succ) → ∀ x : Fin (N + 1), P x`.
   - Every nonempty predicate `P : Fin (N + 1) → Prop` has a minimum element
     `m` (`P m ∧ ∀ x, P x → m ≤ x`).
3. Relational addition `addRel x y z := x.val + y.val = z.val` on `Fin (N + 1)`:
   - functionality (`addRel x y z₁ → addRel x y z₂ → z₁ = z₂`),
   - commutativity (`addRel x y z ↔ addRel y x z`),
   - left/right cancellation (`addRel x y₁ z → addRel x y₂ z → y₁ = y₂`),
   - identity (`addRel x 0 x`),
   - non-totality witness at the top element: for `N ≥ 1`, there is NO
     `z : Fin (N + 1)` with `addRel (Fin.last N) ⟨1, by omega⟩ z`.

Not stated: finite axiomatizability of `PA^top` and end-extensions to models
of `IΔ_0`.

Credit: @yhay81
-/

namespace OMA.S_mo_327057

/-- Ternary addition predicate `x + y = z` inside the bounded domain `Fin (N + 1)`. -/
def addRel {N : ℕ} (x y z : Fin (N + 1)) : Prop :=
  x.val + y.val = z.val

theorem main : ∀ N : ℕ, (∀ x : Fin (N + 1), (0 : Fin (N + 1)) ≤ x ∧ x ≤ Fin.last N ∧ (x ≠ Fin.last N → ∃ y : Fin (N + 1), x < y ∧ ∀ z : Fin (N + 1), x < z → y ≤ z)) ∧ (∀ P : Fin (N + 1) → Prop, P 0 → (∀ k : Fin N, P k.castSucc → P k.succ) → ∀ x : Fin (N + 1), P x) ∧ (∀ P : Fin (N + 1) → Prop, (∃ x : Fin (N + 1), P x) → ∃ m : Fin (N + 1), P m ∧ ∀ x : Fin (N + 1), P x → m ≤ x) ∧ (∀ x y y₁ y₂ z z₁ z₂ : Fin (N + 1), (addRel x y z₁ → addRel x y z₂ → z₁ = z₂) ∧ (addRel x y z ↔ addRel y x z) ∧ (addRel x y₁ z → addRel x y₂ z → y₁ = y₂) ∧ addRel x 0 x) ∧ (∀ hN : 1 ≤ N, ¬ ∃ z : Fin (N + 1), addRel (Fin.last N) ⟨1, by omega⟩ z) := by sorry

end OMA.S_mo_327057
