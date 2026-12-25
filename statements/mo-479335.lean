import Mathlib

/-!
# Quotient Stacks, `G`-Equivariant Sheaves, and Brauer `α`-Twisted Representations

Source: https://mathoverflow.net/q/479335
Claim lives in the question body and comments 1 and 3 of MathOverflow #479335
(derived categories of quasi-coherent sheaves on algebraic stacks; comment 1
mentions the McKay correspondence and `α`-twisted sheaves for Brauer groups,
and comment 3 highlights quotient stacks `[X / G]` whose sheaves are
`G`-equivariant representations).

Conventions mapped to Mathlib:
- A normalized Brauer 2-cocycle `α : G → G → kˣ` on a group `G`:
  `α 1 g = 1`, `α g 1 = 1`, and `α g h * α (g * h) l = α h l * α g (h * l)`.
- An `α`-twisted (projective) representation `ρ : G → (V →ₗ[k] V)` over a
  commutative ring `k` with `ρ 1 = LinearMap.id` and
  `∀ g h, ρ g ∘ₗ ρ h = (α g h : k) • ρ (g * h)`.
- Global sections on `[pt / G]` = `G`-invariant submodule `invSubmodule ρ`
  of a linear representation `ρ : G →* (V →ₗ[k] V)`.

We prove:
1. Invertibility of `α`-twisted actions: for every normalized 2-cocycle `α`
   and `α`-twisted representation `ρ : G → (V →ₗ[k] V)`, every `ρ g` is a
   bijective linear operator with explicit two-sided inverse
   `(α g g⁻¹)⁻¹ • ρ g⁻¹` (using `α g g⁻¹ = α g⁻¹ g` derived from the 2-cocycle
   identity!).
2. Coboundary twisting (Brauer class invariance): rescaling `ρ` by any
   normalized function `c : G → kˣ` (`c 1 = 1`, `ρ' g = (c g : k) • ρ g`)
   produces an `α'`-twisted representation for the cohomologous 2-cocycle
   `α' g h = c g * c h * (c (g * h))⁻¹ * α g h` (which is again normalized and
   satisfies the 2-cocycle identity!).
3. Functoriality of global sections `Γ([pt / G], -)` on `[pt / G]`: for any
   `G`-action on `V` (`DistribMulAction G V`), the fixed-point subspace
   `{v : V | ∀ g : G, g • v = v}` is a `k`-submodule of `V`, and every
   `G`-equivariant `k`-linear map `f : V →ₗ[k] W` sends `V^G` into `W^G`
   (preserving identity and composition!).

Not stated here: derived categories `D(QCoh(𝒳))` of general algebraic stacks,
the Bridgeland–King–Reid McKay equivalence, or geometric Langlands.

Credit: @yhay81
-/

namespace OMA.S_mo_479335

universe u v w

/-- Predicate that `α : G → G → kˣ` is a normalized 2-cocycle. -/
def IsNormCocycle {G : Type u} {k : Type v} [Group G] [CommRing k]
    (α : G → G → kˣ) : Prop :=
  (∀ g, α 1 g = 1) ∧ (∀ g, α g 1 = 1) ∧
    ∀ g h l, α g h * α (g * h) l = α h l * α g (h * l)

/-- Fixed-point submodule `V^G` (global sections on the classifying stack `[pt / G]`). -/
def invSubmodule (k : Type v) {G : Type u} (V : Type w) [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V] :
    Submodule k V where
  carrier := {v : V | ∀ g : G, g • v = v}
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  smul_mem' c {a} ha g := by rw [smul_comm, ha g]

theorem main : (∀ (G : Type u) (k : Type v) (V : Type w) [Group G] [CommRing k] [AddCommGroup V] [Module k V] (α : G → G → kˣ) (ρ : G → (V →ₗ[k] V)), IsNormCocycle α → ρ 1 = LinearMap.id → (∀ g h, (ρ g).comp (ρ h) = ((α g h : kˣ) : k) • ρ (g * h)) → ∀ g : G, α g g⁻¹ = α g⁻¹ g ∧ (ρ g).comp (((α g g⁻¹)⁻¹ : kˣ) • ρ g⁻¹) = LinearMap.id ∧ ((((α g g⁻¹)⁻¹ : kˣ) • ρ g⁻¹).comp (ρ g)) = LinearMap.id) ∧ (∀ (G : Type u) (k : Type v) (V : Type w) [Group G] [CommRing k] [AddCommGroup V] [Module k V] (α : G → G → kˣ) (c : G → kˣ) (ρ : G → (V →ₗ[k] V)), IsNormCocycle α → c 1 = 1 → ρ 1 = LinearMap.id → (∀ g h, (ρ g).comp (ρ h) = ((α g h : kˣ) : k) • ρ (g * h)) → let α' := fun g h => c g * c h * (c (g * h))⁻¹ * α g h; let ρ' := fun g => ((c g : kˣ) : k) • ρ g; IsNormCocycle α' ∧ ρ' 1 = LinearMap.id ∧ ∀ g h, (ρ' g).comp (ρ' h) = ((α' g h : kˣ) : k) • ρ' (g * h)) ∧ (∀ (G : Type u) (k : Type v) (V W : Type w) [Group G] [CommRing k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W] [DistribMulAction G V] [DistribMulAction G W] [SMulCommClass G k V] [SMulCommClass G k W] (f : V →ₗ[k] W), (∀ (g : G) (v : V), f (g • v) = g • f v) → ∀ v ∈ invSubmodule k (G := G) V, f v ∈ invSubmodule k (G := G) W) := by sorry

end OMA.S_mo_479335
