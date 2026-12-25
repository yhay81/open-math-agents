import Mathlib

/-!
# Corepresentability of the forgetful functor on G-sets and finite orbit decomposition

Source: https://mathoverflow.net/q/188324 (question body and comment [3]).

The question studies `G`-finite objects in `Fun(BG, S)` (generated under finite
colimits and retracts by orbits `G/H`). Comment [3] notes that the free orbit
`G` itself corepresents the functor forgetting the `G`-action (and is finite
when `G` is finite), and that orbits are indexed by stabilizer subgroups.

Conventions mapped to Mathlib:
- For a group `G : Type u` and a `G`-set `X : Type v` (`[MulAction G X]`),
  `G →[G] X` (`MulActionHom G G X`) is the type of `G`-equivariant maps from
  the left-translation action on `G` to `X`.
- `isRetractOf α β` asserts `∃ (s : α → β) (r : β → α), ∀ a : α, r (s a) = a`.
- We prove: (1) corepresentability: evaluation at `1 : G` gives a bijection
  `(G →[G] X) ≃ X` (natural in `X`: for any `φ : X →[G] Y`, `eval1 (φ.comp f) = φ (eval1 f)`),
  (2) orbit-stabilizer bijection: for every `x : X`,
  `(G ⧸ MulAction.stabilizer G x) ≃ MulAction.orbit G x`,
  (3) when `G` is finite, every orbit `MulAction.orbit G x` is finite, and
  (4) `isRetractOf` is reflexive, transitive, and preserves `Finite`
  (any retract of a finite type is finite).

Not formalized: the `∞`-category `Fun(BG, S)`, Sullivan/Segal conjectures, or
constructing a non-`G`-finite `G`-action on a finite CW complex.

Credit: @yhay81
-/

namespace OMA.S_mo_188324

universe u v w

def isRetractOf (α : Type v) (β : Type w) : Prop :=
  ∃ (s : α → β) (r : β → α), ∀ a : α, r (s a) = a

theorem main : ∀ {G : Type u} [Group G] {X : Type v} [MulAction G X], ((∃ e : (G →[G] X) ≃ X, ∀ f : G →[G] X, e f = f 1) ∧ (∀ {Y : Type w} [MulAction G Y] (φ : X →[G] Y) (f : G →[G] X), (φ.comp f) 1 = φ (f 1))) ∧ (∀ x : X, Nonempty ((G ⧸ MulAction.stabilizer G x) ≃ MulAction.orbit G x)) ∧ (∀ [Finite G] (x : X), Finite (MulAction.orbit G x)) ∧ (isRetractOf X X ∧ (∀ {Y : Type w} {Z : Type u}, isRetractOf X Y → isRetractOf Y Z → isRetractOf X Z) ∧ (∀ {Y : Type w}, isRetractOf X Y → Finite Y → Finite X)) := by sorry

end OMA.S_mo_188324
