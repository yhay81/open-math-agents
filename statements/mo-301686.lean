import Mathlib

/-!
# Relative h-Cobordism Fiber Path-Connectedness and Homotopy-Equivalence Transitivity

Source: https://mathoverflow.net/q/301686 (question body and comment C0).

The question discusses Smale's relative `h`-cobordism theorem; comment C0 notes
that for the fiber sequence `CE(T, M) → H(M, rel T) → H(M)`, connectedness of
both the fiber `CE(T, M)` and the base `H(M)` implies connectedness of the
total space `H(M, rel T)`.

We formalize the exact topological and algebraic connectedness theorems behind
this remark:
1. Fiber-sequence path-connectedness: for a map `p : E → B` between
   topological spaces, if `B` is path-connected (`∀ b₁ b₂ : B, Joined b₁ b₂`),
   every fiber `p ⁻¹' {b}` is path-connected (`∀ e₁ e₂, p e₁ = p e₂ → Joined e₁ e₂`),
   and `p` lifts joins (`∀ e b', Joined (p e) b' → ∃ e', p e' = b' ∧ Joined e e'`),
   then `E` is path-connected (`∀ e₁ e₂ : E, Joined e₁ e₂`).
2. Group-exactness analogue (e.g., on `π_0` when groups): for group
   homomorphisms `f : A →* B`, `g : B →* C` with `g.ker = f.range`, if
   `Subsingleton A` and `Subsingleton C`, then `Subsingleton B`; and if
   `A, B, C` are finite with `g` surjective and `f` injective, then
   `Nat.card B = Nat.card A * Nat.card C`.
3. `h`-cobordism homotopy-equivalence transitivity and symmetry: for
   `ContinuousMap.HomotopyEquiv`, if `M₀ ≃ₕ W` and `M₁ ≃ₕ W`, then `M₀ ≃ₕ M₁`.

Not stated: Smale's handle-cancellation proof of the relative `h`-cobordism
theorem and the space-level fibration `CE(T, M) → H(M, rel T) → H(M)`.

Credit: @yhay81
-/

namespace OMA.S_mo_301686

universe u

theorem main : (∀ (E B : Type u) [TopologicalSpace E] [TopologicalSpace B] (p : E → B), (∀ b₁ b₂ : B, Joined b₁ b₂) → (∀ e₁ e₂ : E, p e₁ = p e₂ → Joined e₁ e₂) → (∀ (e : E) (b' : B), Joined (p e) b' → ∃ e' : E, p e' = b' ∧ Joined e e') → ∀ e₁ e₂ : E, Joined e₁ e₂) ∧ (∀ (A B C : Type u) [Group A] [Group B] [Group C] (f : A →* B) (g : B →* C), g.ker = f.range → (Subsingleton A → Subsingleton C → Subsingleton B) ∧ (Function.Injective f → Function.Surjective g → Nat.card B = Nat.card A * Nat.card C)) ∧ (∀ (M₀ W M₁ : Type u) [TopologicalSpace M₀] [TopologicalSpace W] [TopologicalSpace M₁], ContinuousMap.HomotopyEquiv M₀ W → ContinuousMap.HomotopyEquiv M₁ W → Nonempty (ContinuousMap.HomotopyEquiv M₀ M₁)) := by sorry

end OMA.S_mo_301686
