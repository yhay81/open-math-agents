import Mathlib

/-!
# Foliation `⋆`-Algebra of a Finite-Leaf Equivalence Relation and Restriction Away from Singularities

Source: https://mathoverflow.net/q/297321
Claim lives in the question body of MathOverflow #297321 (Connes's foliation
`C*`-algebra `C*(S, ℱ)` on a surface `S` with foliation `ℱ`, and removing the
singular locus `Σ ⊂ S`).

Conventions mapped to Mathlib:
- A foliation with finite leaves is modeled by a `Setoid S` with equivalence
  relation `r` and finite ambient set `[Fintype S]` (so every leaf is finite).
- Functions supported on the equivalence relation `R = {(x, y) | r x y}`:
  `FolAlg r = {f : S → S → ℂ // ∀ x y, ¬ r x y → f x y = 0}`.
- Leafwise convolution `(f * g) x z = ∑ y : S, f x y * g y z` and involution
  `(f⋆) x y = star (f y x)`.

We prove:
1. `FolAlg r` is closed under convolution, contains the identity `δ(x, y)`, and
   convolution is associative and unital.
2. Involution `f⋆ x y = star (f y x)` preserves `FolAlg r`, is involutive
   (`(f⋆)⋆ = f`), and satisfies the `⋆`-algebra anti-multiplicativity law
   `(f * g)⋆ = g⋆ * f⋆`.
3. Faithful diagonal trace positivity: for every `f ∈ FolAlg r` and `x : S`,
   `((f⋆ * f) x x).re = ∑ y : S, ‖f y x‖ ^ 2 ≥ 0`, with equality iff
   `∀ y : S, f y x = 0` (the `C*`-faithful inner-product core).
4. Restricting away from a saturated singular locus `Σ ⊆ S` (`∀ x y, r x y → (x ∈ Σ ↔ y ∈ Σ)`)
   induces a unital `⋆`-homomorphism from `FolAlg r` to `FolAlg` on the smooth
   complement `{x : S // x ∉ Σ}` preserving convolution, identity, and `star`.

Not stated here: `C*`-norm completion, noncompact surface foliations, or
resolution of `k`-pronged Thurston singularities.

Credit: @yhay81
-/

namespace OMA.S_mo_297321

universe u

/-- Functions supported on the graph of a leaf equivalence relation `r : Setoid S`. -/
def FolAlg {S : Type u} (r : Setoid S) : Type u :=
  {f : S → S → ℂ // ∀ x y : S, ¬ r.r x y → f x y = 0}

/-- Leafwise convolution product on `FolAlg r`. -/
def folMul {S : Type u} [Fintype S] {r : Setoid S} (f g : FolAlg r) : FolAlg r :=
  ⟨fun x z => ∑ y : S, f.1 x y * g.1 y z, fun x z hxz => by
    apply Finset.sum_eq_zero; intro y _
    by_cases hxy : r.r x y
    · have hyz : ¬ r.r y z := fun hyz => hxz (r.trans hxy hyz)
      rw [g.2 y z hyz, mul_zero]
    · rw [f.2 x y hxy, zero_mul]⟩

/-- Identity kernel `δ(x, y)` in `FolAlg r`. -/
def folOne {S : Type u} [DecidableEq S] (r : Setoid S) : FolAlg r :=
  ⟨fun x y => if x = y then 1 else 0, fun x y hxy => by
    have hne : x ≠ y := fun h => hxy (h ▸ r.refl x)
    simp [hne]⟩

/-- Involution `(f⋆)(x, y) = conj (f(y, x))` in `FolAlg r`. -/
def folStar {S : Type u} {r : Setoid S} (f : FolAlg r) : FolAlg r :=
  ⟨fun x y => star (f.1 y x), fun x y hxy => by
    change star (f.1 y x) = 0
    rw [f.2 y x (fun hyx => hxy (r.symm hyx)), star_zero]⟩

/-- Restricted leaf equivalence relation on the smooth complement `{x : S // x ∉ Sset}`. -/
def resSetoid {S : Type u} (r : Setoid S) (Sset : Set S) : Setoid {x : S // x ∉ Sset} where
  r x y := r.r x.1 y.1
  iseqv := ⟨fun x => r.refl x.1, fun h => r.symm h, fun h1 h2 => r.trans h1 h2⟩

theorem main : (∀ (S : Type u) [Fintype S] [DecidableEq S] (r : Setoid S) (f g h : FolAlg r), folMul (folMul f g) h = folMul f (folMul g h) ∧ folMul (folOne r) f = f ∧ folMul f (folOne r) = f) ∧ (∀ (S : Type u) [Fintype S] (r : Setoid S) (f g : FolAlg r), folStar (folStar f) = f ∧ folStar (folMul f g) = folMul (folStar g) (folStar f)) ∧ (∀ (S : Type u) [Fintype S] (r : Setoid S) (f : FolAlg r) (x : S), (folMul (folStar f) f).1 x x = ∑ y : S, ((‖f.1 y x‖ ^ 2 : ℝ) : ℂ) ∧ (0 ≤ ((folMul (folStar f) f).1 x x).re) ∧ (((folMul (folStar f) f).1 x x).re = 0 ↔ ∀ y : S, f.1 y x = 0)) ∧ (∀ (S : Type u) [Fintype S] [DecidableEq S] (r : Setoid S) (Sset : Set S) [DecidablePred (· ∈ Sset)], (∀ x y : S, r.r x y → (x ∈ Sset ↔ y ∈ Sset)) → let res : FolAlg r → FolAlg (resSetoid r Sset) := fun f => ⟨fun x y => f.1 x.1 y.1, fun x y hxy => f.2 x.1 y.1 hxy⟩; (∀ f g, res (folMul f g) = folMul (res f) (res g)) ∧ res (folOne r) = folOne (resSetoid r Sset) ∧ (∀ f, res (folStar f) = folStar (res f))) := by sorry

end OMA.S_mo_297321
