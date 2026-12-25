import Mathlib

/-!
# First-Order Deformations Over `k[ε]` and Normalized Hochschild `HH²` (MO 207245)

Source: https://mathoverflow.net/q/207245
Claim lives in Comment C[11]:
- Question asks about the moduli prestack `F` of `R`-linear stable categories / dg-categories.
- Comment C[11] asks: "if `F` is the prestack (say we work over some ring `k`), can we describe
  `F(k[ε])`?"

Conventions mapped to Mathlib:
- As the fundamental algebraic case (one-object `k`-linear categories = associative unital
  `k`-algebras), for any commutative ring `k : Type u` and associative unital `k`-algebra
  `A : Type u`:
  1. A first-order deformation multiplication `(a, b) *' (x, y) = (a * x, a * y + b * x + c a x)`
     on `A × A` (modeling `A ⊗_k k[ε]/(ε²)`) induced by a `k`-bilinear map `c : A →ₗ[k] A →ₗ[k] A`
     is associative with unit `(1, 0)` if and only if `c` is a normalized Hochschild 2-cocycle:
     `c 1 a = 0`, `c a 1 = 0`, and `a * c b d - c (a * b) d + c a (b * d) - c a b * d = 0`.
  2. For two normalized Hochschild 2-cocycles `c₁, c₂` and a `k`-linear map `g : A →ₗ[k] A`, the
     infinitesimal map `Φ_g (a, b) = (a, b + g a)` is a unital multiplication-preserving bijection
     between `(A × A, *'₁)` and `(A × A, *'₂)` (reducing to `id` mod `ε`) if and only if
     `g 1 = 0` and `c₁ a b - c₂ a b = a * g b - g (a * b) + g a * b` (a normalized Hochschild
     2-coboundary).
  3. The quotient of first-order deformations by gauge equivalence is canonically in bijection with
     `HH²(A, A) := Z2 k A ⧸ B2 k A`.
  4. Rigidity vs. non-rigidity: `k` itself is rigid (`Z2 k k = ⊥`), whereas for every nontrivial
     commutative ring `k`, the dual-number algebra `DualNumber k = k[x]/(x²)` has a nonzero class
     in `HH²(DualNumber k, DualNumber k)` given by `c(a, b) = (a.snd * b.snd, 0)` (the deformation
     `x² = ε`).

What is not stated: higher derived deformations / dg-categories / stable `∞`-categories or the
full Hochschild cochain complex in all degrees `n ≥ 3`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_207245

/-- The `k`-submodule of normalized Hochschild 2-cocycles `Z²(A, A)`. -/
def Z2 (k : Type u) (A : Type u) [CommRing k] [Ring A] [Algebra k A] :
    Submodule k (A →ₗ[k] A →ₗ[k] A) where
  carrier := {c | (∀ a : A, c 1 a = 0) ∧ (∀ a : A, c a 1 = 0) ∧
    ∀ a b d : A, a * c b d - c (a * b) d + c a (b * d) - c a b * d = 0}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp⟩
  add_mem' := fun {c₁ c₂} h₁ h₂ =>
    ⟨fun a => by simp [h₁.1 a, h₂.1 a],
     fun a => by simp [h₁.2.1 a, h₂.2.1 a],
     fun a b d => by
       have e₁ := h₁.2.2 a b d
       have e₂ := h₂.2.2 a b d
       change a * (c₁ b d + c₂ b d) - (c₁ (a * b) d + c₂ (a * b) d) +
         (c₁ a (b * d) + c₂ a (b * d)) - (c₁ a b + c₂ a b) * d = 0
       calc a * (c₁ b d + c₂ b d) - (c₁ (a * b) d + c₂ (a * b) d) +
             (c₁ a (b * d) + c₂ a (b * d)) - (c₁ a b + c₂ a b) * d
           = (a * c₁ b d - c₁ (a * b) d + c₁ a (b * d) - c₁ a b * d) +
             (a * c₂ b d - c₂ (a * b) d + c₂ a (b * d) - c₂ a b * d) := by noncomm_ring
         _ = 0 := by rw [e₁, e₂, add_zero]⟩
  smul_mem' := fun r {c} hc =>
    ⟨fun a => by simp [hc.1 a],
     fun a => by simp [hc.2.1 a],
     fun a b d => by
       change a * (r • c b d) - r • c (a * b) d + r • c a (b * d) - (r • c a b) * d = 0
       rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← smul_add, ← smul_sub,
         hc.2.2 a b d, smul_zero]⟩

/-- The Hochschild differential `δ¹ : {g : A →ₗ[k] A // g 1 = 0} →ₗ[k] Z2 k A`. -/
def d1 (k : Type u) (A : Type u) [CommRing k] [Ring A] [Algebra k A]
    (g : A →ₗ[k] A) : A →ₗ[k] A →ₗ[k] A :=
  LinearMap.mk₂ k (fun a b => a * g b - g (a * b) + g a * b)
    (fun a₁ a₂ b => by rw [add_mul, add_mul, map_add, map_add]; noncomm_ring)
    (fun r a b => by
      simp only [Algebra.smul_mul_assoc, map_smul, smul_add, smul_sub])
    (fun a b₁ b₂ => by rw [mul_add, mul_add, map_add, map_add]; noncomm_ring)
    (fun r a b => by
      simp only [Algebra.mul_smul_comm, map_smul, smul_add, smul_sub])

/-- The `k`-submodule of normalized Hochschild 2-coboundaries `B²(A, A) ⊆ Z²(A, A)`. -/
def B2 (k : Type u) (A : Type u) [CommRing k] [Ring A] [Algebra k A] :
    Submodule k (A →ₗ[k] A →ₗ[k] A) where
  carrier := {c | ∃ g : A →ₗ[k] A, g 1 = 0 ∧ ∀ a b : A, c a b = d1 k A g a b}
  zero_mem' := ⟨0, rfl, fun _ _ => by simp [d1]⟩
  add_mem' := fun {c₁ c₂} ⟨g₁, hg₁, he₁⟩ ⟨g₂, hg₂, he₂⟩ =>
    ⟨g₁ + g₂, by simp [hg₁, hg₂], fun a b => by
      change c₁ a b + c₂ a b = a * (g₁ b + g₂ b) - (g₁ (a * b) + g₂ (a * b)) + (g₁ a + g₂ a) * b
      rw [he₁ a b, he₂ a b]
      dsimp only [d1, LinearMap.mk₂_apply]
      noncomm_ring⟩
  smul_mem' := fun r {c} ⟨g, hg, he⟩ =>
    ⟨r • g, by simp [hg], fun a b => by
      change r • c a b = _
      rw [he a b]
      dsimp only [d1, LinearMap.mk₂_apply]
      simp only [LinearMap.smul_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_add, smul_sub]⟩

/-- The deformed multiplication on `A × A` associated to `c : A →ₗ[k] A →ₗ[k] A`. -/
def defMul {k : Type u} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (c : A →ₗ[k] A →ₗ[k] A) (p q : A × A) : A × A :=
  (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + c p.1 q.1)

/-- Gerstenhaber classification of first-order `k[ε]`-deformations by normalized `HH²(A, A)`,
rigidity of `k`, and nontrivial deformation of `DualNumber k`. -/
theorem main : ∀ (k : Type u) [CommRing k], (∀ (A : Type u) [Ring A] [Algebra k A], B2 k A ≤ Z2 k A ∧ (∀ c : A →ₗ[k] A →ₗ[k] A, ((∀ p q r : A × A, defMul c (defMul c p q) r = defMul c p (defMul c q r)) ∧ (∀ p : A × A, defMul c (1, 0) p = p ∧ defMul c p (1, 0) = p)) ↔ c ∈ Z2 k A) ∧ (∀ (c₁ c₂ : Z2 k A) (g : A →ₗ[k] A), ((g 1 = 0 ∧ ∀ p q : A × A, ((defMul c₁.1 p q).1, (defMul c₁.1 p q).2 + g (defMul c₁.1 p q).1) = defMul c₂.1 (p.1, p.2 + g p.1) (q.1, q.2 + g q.1)) ↔ (g 1 = 0 ∧ ∀ a b : A, c₁.1 a b - c₂.1 a b = d1 k A g a b))) ∧ (∀ c₁ c₂ : Z2 k A, (∃ g : A →ₗ[k] A, g 1 = 0 ∧ ∀ a b : A, c₁.1 a b - c₂.1 a b = d1 k A g a b) ↔ c₁.1 - c₂.1 ∈ B2 k A)) ∧ Z2 k k = ⊥ ∧ (Nontrivial k → ∃ c : Z2 k (DualNumber k), c.1 ∉ B2 k (DualNumber k)) := by sorry

end OMA.S_mo_207245
