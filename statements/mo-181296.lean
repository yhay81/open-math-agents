import Mathlib

/-!
# Regular Local Rings in Mixed Characteristic: Quotient by `p`

Source: https://mathoverflow.net/questions/181296 (question body on a regular
local ring `R` in mixed characteristic `(0, p)` such that `R / pR` is regular).

1. Regular parameter drop on the Zariski cotangent space `𝔪 / 𝔪²`: for any
   finite-dimensional `k`-vector space `V` (modeling `𝔪 / 𝔪²`) and any nonzero
   element `pbar : V` (modeling `p ∉ 𝔪²`, which characterizes regularity of
   `R / pR`!), the quotient `V ⧸ (k · pbar)` has dimension `finrank V - 1`
   (so `finrank (V ⧸ span {pbar}) + 1 = finrank V`).
2. Special fiber integrality: for any commutative ring `R` and element `p : R`,
   `R ⧸ Ideal.span {p}` is an integral domain **if and only if** `p` is prime
   (when `p ≠ 0`, `Prime p`) — matching the condition that the special fiber
   is reduced and irreducible locally at `x`.

What is not formalized: constructing projective models over `ℤ_p` whose
special fiber is smooth away from codimension 2 (resolution in mixed char).

Credit: @yhay81
-/

namespace OMA.S_mo_181296

theorem main : (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (pbar : V), pbar ≠ 0 → Module.finrank k (V ⧸ Submodule.span k {pbar}) + 1 = Module.finrank k V) ∧ (∀ (R : Type) [CommRing R] (p : R), p ≠ 0 → (IsDomain (R ⧸ Ideal.span {p}) ↔ Prime p)) := by sorry

end OMA.S_mo_181296
