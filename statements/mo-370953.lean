import Mathlib

/-!
# Monodromy Weight Filtration for `N² = 0`: `gr₁ ≃ₗ gr₋₁` and `dim gr₀`

Source: https://mathoverflow.net/questions/370953 (question body on the
monodromy weight filtration `W_•` associated to a nilpotent monodromy logarithm
`N` on the limiting mixed Hodge structure).

For any field `K`, `K`-vector space `V`, and endomorphism `N : Module.End K V`
satisfying `N ^ 2 = 0` (the Deligne weight filtration `0 = W_{-2} ⊆ W_{-1} = im N
⊆ W_0 = ker N ⊆ W_1 = V`):
1. `LinearMap.range N ≤ LinearMap.ker N` (`W_{-1} ≤ W_0`).
2. `N` induces a `K`-linear equivalence `gr₁ = V ⧸ ker N ≃ₗ[K] im N = gr_{-1}`
   (Deligne's hard-Lefschetz property of the monodromy weight filtration!).
3. For finite-dimensional `V`: `finrank (ker N ⧸ im N) + 2 * finrank (im N) = finrank V`
   (the exact symmetry `dim gr₁ = dim gr_{-1}`!).

What is not formalized: the multiplicative structure on the monodromy weight
spectral sequence for higher nilpotency index `N^{m+1} = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_370953

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (N : Module.End K V), N ^ 2 = 0 → LinearMap.range N ≤ LinearMap.ker N ∧ Nonempty ((V ⧸ LinearMap.ker N) ≃ₗ[K] LinearMap.range N) ∧ (FiniteDimensional K V → Module.finrank K (LinearMap.ker N ⧸ Submodule.comap (LinearMap.ker N).subtype (LinearMap.range N)) + 2 * Module.finrank K (LinearMap.range N) = Module.finrank K V) := by sorry

end OMA.S_mo_370953
