import Mathlib

/-!
# Local Euler Obstruction: Invertibility of Unitriangular Maps on Finite Posets

Source: https://mathoverflow.net/questions/205972 (question body on the local
Euler obstruction isomorphism `Eu : Z_* X → F_* X` between cycles and
constructible functions).

1. Unitriangular `ℤ`-automorphism on a finite poset: let `P` be a finite
   partially ordered set (modeling strata of a stratified variety) and let
   `M : Matrix P P ℤ` be unitriangular (`∀ p, M p p = 1` and
   `∀ p q, M p q ≠ 0 → q ≤ p`, modeling `Eu(V_p)(q)` supported in `V_q ⊆ V_p`
   with value `1` on the smooth locus `V_p`). Then:
   - `M.det = 1` (hence `M` is invertible over `ℤ`, giving an isomorphism
     `(P → ℤ) ≃ₗ[ℤ] (P → ℤ)` — the combinatorial model of `Eu : Z_* ≃+ F_*`!).
   - The fundamental cycle vector `f` solves `M.mulVec f = 1` uniquely, and at
     every open/smooth stratum `p` (`∀ q, q ≤ p → q = p`, with `q ≤ p` meaning
     `p` lies in the closure of `q`), `f p = 1`!
2. Smooth case: if `M = 1`, then `M.mulVec (fun _ ↦ 1) = (fun _ ↦ 1)` (`Eu([X]) = 1_X`).

What is not formalized: Nash blow-ups, Segre classes, or MacPherson's Chern
transformation on singular complex algebraic varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_205972

theorem main : ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P] (M : Matrix P P ℤ), (∀ p : P, M p p = 1) → (∀ p q : P, M p q ≠ 0 → q ≤ p) → Function.Bijective M.mulVec ∧ (∀ c : P → ℤ, ∃! f : P → ℤ, M.mulVec f = c) ∧ (∀ f : P → ℤ, M.mulVec f = (fun _ ↦ 1) → ∀ p : P, (∀ q : P, q ≤ p → q = p) → f p = 1) := by sorry

end OMA.S_mo_205972
