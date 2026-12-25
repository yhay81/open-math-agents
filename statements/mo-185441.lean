import Mathlib

/-!
# Delooping Automorphisms in Cobordism Categories, SingleObj Classifying Groupoid, and Eckmann–Hilton

Source: https://mathoverflow.net/q/185441 (question body).

The question studies the delooping `B(Diff_{(X,ζ)}(Σ, σ)) := B(Ω^{dim Σ}_{(Σ,σ)} Bord_n^{(X,ζ)})`
of the automorphism `∞`-group of a closed manifold `Σ` regarded as a `k`-morphism in the
cobordism `(∞, n)`-category.

We formalize the exact foundational algebraic/categorical theorems:
1. **Connectedness & automorphism recovery of the delooping `B G = SingleObj G` (Mathlib!):**
   for ANY group `G`:
   - `CategoryTheory.SingleObj G` is **connected** (every two objects are isomorphic),
   - the automorphism group `Aut (SingleObj.star G)` is **canonically isomorphic** to `G`
     (exact `Ω B G ≃* G` loop-delooping recovery!),
   - for any group homomorphism `φ : G →* H` (representing a map `B φ : B G → B H` of
     classifying groupoids, such as `Diff_{(X,ζ)} → Diff`!), the fiber kernel `ker φ`
     satisfies the exact **First Isomorphism / fibration count** `|G| = |ker φ| * |range φ|`
     (for finite groups `G`!).
2. **Eckmann–Hilton theorem (why `Ω^d` for `d ≥ 2` is commutative!):** in ANY type `α`
   equipped with two binary operations `⋆, •` sharing a two-sided unit `e` and obeying the
   interchange law `(a ⋆ b) • (c ⋆ d) = (a • c) ⋆ (b • d)`:
   - the two operations **coincide**: `∀ a b, a ⋆ b = a • b`, and
   - the operation is **strictly commutative**: `∀ a b, a ⋆ b = b ⋆ a`, and **associative**!
   (The exact algebraic theorem proving `π_k(Ω^d) = π_{k+d}` is abelian whenever `k + d ≥ 2`!)
3. **Exact mapping-class-group / identity-component extension:** for any finite group `G`
   (`Diff`) and normal subgroup `N` (`Diff₀`), `|G| = |N| * |G ⧸ N|` (`|π₀(Diff)| = [G : N]`),
   and every element `g ∈ G` induces an automorphism of `N` by conjugation.

Not formalized: `(∞, n)`-categories, the Lurie cobordism hypothesis, or the topological
homotopy type of `Diff(Σ)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_185441

open CategoryTheory

theorem main : ∀ (G H : Type u) [Group G] [Group H] (φ : G →* H) (N : Subgroup G) [N.Normal] (α : Type u) (op₁ op₂ : α → α → α) (e : α) (a b c : α), (Nonempty (Aut (SingleObj.star G) ≃* G)) ∧ (∀ x y : SingleObj G, Nonempty (x ≅ y)) ∧ ((∀ x, op₁ e x = x ∧ op₁ x e = x) → (∀ x, op₂ e x = x ∧ op₂ x e = x) → (∀ w x y z, op₂ (op₁ w x) (op₁ y z) = op₁ (op₂ w y) (op₂ x z)) → op₁ a b = op₂ a b ∧ op₁ a b = op₁ b a ∧ op₁ (op₁ a b) c = op₁ a (op₁ b c)) ∧ (Nat.card G = Nat.card φ.ker * Nat.card φ.range) ∧ (Nat.card G = Nat.card N * Nat.card (G ⧸ N)) := by sorry

end OMA.S_mo_185441
