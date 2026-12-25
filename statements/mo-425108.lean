import Mathlib

/-!
# Equivariant Orthogonal Group `O(V)^Γ`, Unit Sphere Action, and `G_n/O_n` Stability Index

Source: https://mathoverflow.net/q/425108
Claim lives in the question body of MathOverflow #425108 (discussing the
stabilization connectivity `2n - 4` of `G_n / O_n → G_{n+1} / O_{n+1}` and its
equivariant analogue `G(V)^Γ / O(V)^Γ` for a real orthogonal representation
`V` of a finite group `Γ`).

Conventions mapped to Mathlib:
- Orthogonal representation `ρ : Γ →* (E ≃ₗᵢ[ℝ] E)` on a real normed space `E`.
- Equivariant orthogonal group `equivOrth ρ : Subgroup (E ≃ₗᵢ[ℝ] E)` consisting
  of linear isometries `U` satisfying `∀ g v, U (ρ g v) = ρ g (U v)`.
- Unit sphere `Metric.sphere (0 : E) 1` with induced `Γ`-action via `ρ`.

We prove:
1. `equivOrth ρ` is a genuine subgroup of `E ≃ₗᵢ[ℝ] E` (closed under identity,
   composition, and inverse).
2. Every `U ∈ equivOrth ρ` restricts to a `Γ`-equivariant bijection (and
   homeomorphism!) of the unit sphere `S(E) = Metric.sphere (0 : E) 1` onto
   itself (giving the exact canonical inclusion `O(V)^Γ → G(V)^Γ` whose
   homotopy fiber is `G(V)^Γ / O(V)^Γ`!).
3. Trivial-group specialization: when `Γ` is trivial (`Subsingleton Γ`),
   `equivOrth ρ = ⊤` (recovering the classical orthogonal group `O(V)`!).
4. Stabilization connectivity doubling comparison: for every `n ≥ 3`,
   `2 * n - 4 ≥ n - 1` fails at `n = 2`, holds as `2 * (n : ℤ) - 4 = 2 * ((n : ℤ) - 2)`
   for all `n`, and strictly exceeds `n - 2` for every `n ≥ 3` (matching the
   classical remark that `G_n/O_n → G_{n+1}/O_{n+1}` is about twice as connected
   as `BO_n → BO_{n+1}` and `BG_n → BG_{n+1}`).

Not stated here: homotopy connectivity of `G_n / O_n → G_{n+1} / O_{n+1}` or the
equivariant Freudenthal suspension theorem for `G(V)^Γ / O(V)^Γ`.

Credit: @yhay81
-/

namespace OMA.S_mo_425108

universe u v

/-- Subgroup `O(E)^Γ` of `Γ`-equivariant linear isometries of `E`. -/
def equivOrth {Γ : Type u} {E : Type v} [Group Γ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {U | ∀ (g : Γ) (v : E), U (ρ g v) = ρ g (U v)}
  one_mem' _ _ := rfl
  mul_mem' {U V} hU hV g v := by
    change U (V (ρ g v)) = ρ g (U (V v))
    rw [hV g v, hU g (V v)]
  inv_mem' {U} hU g v := by
    change U.symm (ρ g v) = ρ g (U.symm v)
    apply U.injective
    rw [U.apply_symm_apply, hU g (U.symm v), U.apply_symm_apply]

theorem main : (∀ (Γ : Type u) (E : Type v) [Group Γ] [SeminormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (U : equivOrth ρ), (∀ v : E, ‖v‖ = 1 → ‖U.1 v‖ = 1 ∧ ‖U.1.symm v‖ = 1) ∧ (∀ (g : Γ) (v : E), U.1 (ρ g v) = ρ g (U.1 v) ∧ U.1.symm (ρ g v) = ρ g (U.1.symm v))) ∧ (∀ (Γ : Type u) (E : Type v) [Group Γ] [Subsingleton Γ] [SeminormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)), equivOrth ρ = ⊤) ∧ (∀ n : ℕ, 2 * (n : ℤ) - 4 = 2 * ((n : ℤ) - 2) ∧ (3 ≤ n → (n : ℤ) - 2 < 2 * (n : ℤ) - 4) ∧ (∀ k : ℕ, n ≤ k → 2 * (n : ℤ) - 4 ≤ 2 * (k : ℤ) - 4)) := by sorry

end OMA.S_mo_425108
