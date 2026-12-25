import Mathlib

/-!
# Double-Coset Uniformization `Γ \ G / K`, Hecke Operators, and Minuscule Cocharacters

Source: https://mathoverflow.net/q/325683
Claim lives in the question body and comments 1 and 3 of MathOverflow #325683
(explaining the analogy between moduli of shtukas and Shimura varieties;
comment 1 notes minuscule cocharacters `(1, …, 1, 0, …, 0)` for `p`-divisible
groups / Dieudonné modules, and comment 3 notes double-coset uniformizations
`G(K) \ G(𝔸) / G(𝒪)` with Hecke actions on cohomology).

Conventions mapped to Mathlib:
- Double-coset equivalence relation `doubleCosetSetoid Γ K : Setoid G`
  for subgroups `Γ, K : Subgroup G` (`x ~ y ↔ ∃ γ ∈ Γ, ∃ k ∈ K, y = γ * x * k`).
- Finite-sum Hecke operator `(heckeOp s f) x = ∑ g ∈ s, f (x * g)` on
  automorphic functions `f : G → A`.
- Minuscule `GL_n` cocharacter `μ : Fin n → ℕ` with `∀ i, μ i ≤ 1`.

We prove:
1. `doubleCosetSetoid Γ K` is a genuine equivalence relation on `G`, and
   multiplying on the left by `γ ∈ Γ` or on the right by `k ∈ K` preserves
   equivalence classes.
2. Left-`Γ`-invariance and linearity of Hecke operators: for any additive
   group `A` and finite subset `s : Finset G`, `heckeOp s` sends
   left-`Γ`-invariant functions to left-`Γ`-invariant functions and preserves
   addition and zero.
3. Commutativity of Hecke operators: if every `g ∈ s` commutes with every
   `h ∈ t`, then `heckeOp s (heckeOp t f) = heckeOp t (heckeOp s f)`.
4. Minuscule cocharacter duality (comment 1): for any `μ : Fin n → ℕ` with
   `∀ i, μ i ≤ 1`, its weight sum satisfies `∑ i, μ i ≤ n`, and its dual
   `μ*(i) = 1 - μ i` is also minuscule with `∑ i, μ i + ∑ i, μ* i = n`
   (matching `height = dim + codim` for `p`-divisible groups).

Not stated here: adele rings `𝔸`, Dieudonné modules over `W(R)`, or geometric
Satake / shtuka cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_325683

universe u v

/-- Double-coset equivalence relation `Γ x K` on a group `G`. -/
def doubleCosetSetoid {G : Type u} [Group G] (Γ K : Subgroup G) : Setoid G where
  r x y := ∃ γ ∈ Γ, ∃ k ∈ K, y = γ * x * k
  iseqv :=
    { refl := fun x => ⟨1, Γ.one_mem, 1, K.one_mem, by simp⟩
      symm := fun {x y} ⟨γ, hγ, k, hk, hy⟩ =>
        ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K.inv_mem hk, by rw [hy]; group⟩
      trans := fun {x y z} ⟨γ1, hγ1, k1, hk1, hy⟩ ⟨γ2, hγ2, k2, hk2, hz⟩ =>
        ⟨γ2 * γ1, Γ.mul_mem hγ2 hγ1, k1 * k2, K.mul_mem hk1 hk2, by rw [hz, hy]; group⟩ }

/-- Finite-sum Hecke operator `(T_s f)(x) = ∑ g ∈ s, f (x * g)`. -/
def heckeOp {G : Type u} {A : Type v} [Mul G] [AddCommMonoid A] (s : Finset G) (f : G → A) : G → A :=
  fun x => ∑ g ∈ s, f (x * g)

theorem main : (∀ (G : Type u) [Group G] (Γ K : Subgroup G) (x : G) (γ : G), γ ∈ Γ → ∀ k : G, k ∈ K → Quotient.mk (doubleCosetSetoid Γ K) (γ * x * k) = Quotient.mk (doubleCosetSetoid Γ K) x) ∧ (∀ (G : Type u) (A : Type v) [Group G] [AddCommGroup A] (Γ : Subgroup G) (s : Finset G) (f₁ f₂ : G → A), ((∀ γ ∈ Γ, ∀ x, f₁ (γ * x) = f₁ x) → ∀ γ ∈ Γ, ∀ x, heckeOp s f₁ (γ * x) = heckeOp s f₁ x) ∧ heckeOp s (fun x => f₁ x + f₂ x) = (fun x => heckeOp s f₁ x + heckeOp s f₂ x) ∧ heckeOp s (fun _ => (0 : A)) = fun _ => 0) ∧ (∀ (G : Type u) (A : Type v) [Group G] [AddCommMonoid A] (s t : Finset G) (f : G → A), (∀ g ∈ s, ∀ h ∈ t, g * h = h * g) → heckeOp s (heckeOp t f) = heckeOp t (heckeOp s f)) ∧ (∀ (n : ℕ) (μ : Fin n → ℕ), (∀ i, μ i ≤ 1) → (∑ i : Fin n, μ i ≤ n) ∧ (∀ i, 1 - μ i ≤ 1) ∧ (∑ i : Fin n, μ i + ∑ i : Fin n, (1 - μ i) = n)) := by sorry

end OMA.S_mo_325683
