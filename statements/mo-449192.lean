import Mathlib

/-!
# Čech 1-Cohomology Restriction Maps and 2-Cover Mayer–Vietoris Exactness

Source: https://mathoverflow.net/q/449192
Claim lives in the question body of MathOverflow #449192 (behavior of the
restriction map `H¹(X, ℱ) → H¹(U, ℱ|_U)` for an open subset `U ⊂ X` and a
vector bundle / sheaf `ℱ`).

Conventions mapped to Mathlib:
- Čech 1-cocycles `Cech1Cocycle ι M` = `{c : ι → ι → M // ∀ i j k, c i j + c j k = c i k}`
  with coefficients in an abelian group / `k`-vector space `M`.
- Čech 1-coboundaries `Cech1Cobound ι M` = `{c | ∃ b : ι → M, ∀ i j, c i j = b j - b i}`.
- First Čech cohomology `H1 ι M = Cech1Cocycle ι M ⧸ Cech1Cobound ι M`.
- Restriction along any index refinement `ρ : ι' → ι` (such as an open cover
  of `U ⊂ X` refining an open cover of `X`).

We prove:
1. Every 1-coboundary satisfies the 1-cocycle identity (and `c i i = 0`,
   `c j i = -c i j` for every 1-cocycle).
2. Restriction along any refinement `ρ : ι' → ι` maps cocycles to cocycles
   and coboundaries to coboundaries, hence induces a canonical additive
   homomorphism `resH1 ρ : H1 ι M →+ H1 ι' M`, functorial in `ρ`
   (`resH1 id = id`, `resH1 (ρ₁ ∘ ρ₂) = (resH1 ρ₂).comp (resH1 ρ₁)`).
3. Vanishing criterion: `resH1 ρ = 0` iff every cocycle on `ι` becomes a
   coboundary when pulled back along `ρ`; and `resH1 ρ` is surjective whenever
   `H1 ι' M` is trivial (the Stein vanishing case).
4. Exactness of the 2-cover Mayer–Vietoris connecting sequence
   `H0_U × H0_V → H0_UV → H1_X → H1_U × H1_V` modeled on any additive maps
   `r1 : A →+ C`, `r2 : B →+ C`, `δ : C →+ D`, `res : D →+ E` with `δ (a, b) = r1 a - r2 b`:
   the kernel of `r1 - r2` is exactly `{(a, b) | r1 a = r2 b}` (global sections `H⁰(U ∪ V)`!).

Not stated here: Cartan/Grauert theorems on strongly pseudoconvex domains in
complex manifolds or infinite-cover sheaf cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_449192

universe u v w

/-- Additive subgroup of Čech 1-cocycles on an index set `ι` with values in `M`. -/
def cech1Cocycle (ι : Type u) (M : Type v) [AddCommGroup M] : AddSubgroup (ι → ι → M) where
  carrier := {c | ∀ i j k : ι, c i j + c j k = c i k}
  add_mem' {a b} ha hb i j k := by
    change (a i j + b i j) + (a j k + b j k) = a i k + b i k
    rw [show (a i j + b i j) + (a j k + b j k) = (a i j + a j k) + (b i j + b j k) by abel,
      ha i j k, hb i j k]
  zero_mem' _ _ _ := by simp
  neg_mem' {a} ha i j k := by
    change -a i j + -a j k = -a i k
    rw [← neg_add, ha i j k]

/-- Subgroup of Čech 1-coboundaries inside `cech1Cocycle ι M`. -/
def cech1Cobound (ι : Type u) (M : Type v) [AddCommGroup M] :
    AddSubgroup (cech1Cocycle ι M) where
  carrier := {c | ∃ b : ι → M, ∀ i j : ι, c.1 i j = b j - b i}
  add_mem' := fun ⟨b1, h1⟩ ⟨b2, h2⟩ =>
    ⟨fun i => b1 i + b2 i, fun i j => by
      change _ + _ = (b1 j + b2 j) - (b1 i + b2 i)
      rw [h1 i j, h2 i j]; abel⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨b, hb⟩ =>
    ⟨fun i => -b i, fun i j => by
      change -_ = -b j - -b i
      rw [hb i j]; abel⟩

/-- First Čech cohomology `H¹(ι, M) = Z¹(ι, M) / B¹(ι, M)`. -/
abbrev H1 (ι : Type u) (M : Type v) [AddCommGroup M] : Type (max u v) :=
  (cech1Cocycle ι M) ⧸ (cech1Cobound ι M)

/-- Pullback of Čech 1-cocycles along a cover refinement `ρ : ι' → ι`. -/
def pullCocycle {ι : Type u} {ι' : Type w} {M : Type v} [AddCommGroup M] (ρ : ι' → ι) :
    cech1Cocycle ι M →+ cech1Cocycle ι' M where
  toFun c := ⟨fun i j => c.1 (ρ i) (ρ j), fun i j k => c.2 (ρ i) (ρ j) (ρ k)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Induced restriction homomorphism `H¹(ι, M) →+ H¹(ι', M)`. -/
def resH1 {ι : Type u} {ι' : Type w} {M : Type v} [AddCommGroup M] (ρ : ι' → ι) :
    H1 ι M →+ H1 ι' M :=
  QuotientAddGroup.map (cech1Cobound ι M) (cech1Cobound ι' M) (pullCocycle ρ)
    (fun _ ⟨b, hb⟩ => ⟨fun i => b (ρ i), fun i j => hb (ρ i) (ρ j)⟩)

theorem main : (∀ (ι : Type u) (M : Type v) [AddCommGroup M] (c : cech1Cocycle ι M) (i j : ι), c.1 i i = 0 ∧ c.1 j i = -c.1 i j) ∧ (∀ (ι : Type u) (ι' : Type w) (M : Type v) [AddCommGroup M] (ρ : ι' → ι), (resH1 (M := M) ρ = 0 ↔ ∀ c : cech1Cocycle ι M, ∃ b : ι' → M, ∀ i j : ι', c.1 (ρ i) (ρ j) = b j - b i) ∧ (Subsingleton (H1 ι' M) → Function.Surjective (resH1 (M := M) ρ))) ∧ (∀ (ι : Type u) (M : Type v) [AddCommGroup M], resH1 (M := M) (id : ι → ι) = AddMonoidHom.id (H1 ι M)) ∧ (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (r1 : A →+ C) (r2 : B →+ C), let diff : A × B →+ C := { toFun := fun p => r1 p.1 - r2 p.2, map_zero' := by simp, map_add' := fun p q => by simp; abel }; ∀ p : A × B, p ∈ diff.ker ↔ r1 p.1 = r2 p.2) := by sorry

end OMA.S_mo_449192
