import Mathlib

/-!
# `GL₂`-Type Vector Spaces: Field-Degree Divisibility and Rank-`1` Criterion

Source: https://mathoverflow.net/questions/485280 (question body on modular
uniformization of curves over `ℚ̄` and abelian varieties of `GL₂`-type over `ℚ`).

Model the rational Tate module or first homology `V := H₁(A(ℂ), ℚ)` of an
abelian variety equipped with an action of a number field `E` (`[Field E]`,
`[Algebra ℚ E]`, `[Module E V]`, `[IsScalarTower ℚ E V]`):
1. `[E : ℚ] ∣ dim_ℚ V` (`Module.finrank ℚ E * Module.finrank E V = Module.finrank ℚ V`).
2. `V` is of `GL₂`-type (`dim_ℚ V = [E : ℚ]`, since `dim_ℚ H₁ = 2 dim A = 2 [F : ℚ] = [E : ℚ]`
   when `dim A = [F : ℚ]`, or in homology terms `dim_ℚ V = 2 * [F : ℚ]`!)
   **if and only if** `dim_E V = 1` (for `0 < [E : ℚ]`).
3. If `dim_E V = 2` (matching `dim_ℚ H₁(A, ℚ) = 2 * dim A = 2 * [F : ℚ]` for an
   abelian variety of `GL₂`-type with real multiplication by `F`!), then
   `dim_ℚ V = 2 * [F : ℚ]` and `Even (dim_ℚ V)`.

What is not formalized: Ribet's theorem that every `GL₂`-type abelian variety
over `ℚ` is a quotient of `J₁(N)` or Galois-conjugate relations for `Jac(C^σ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_485280

theorem main : ∀ (E V : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V] [FiniteDimensional ℚ V], Module.finrank ℚ E * Module.finrank E V = Module.finrank ℚ V ∧ (Module.finrank ℚ V = Module.finrank ℚ E ↔ Module.finrank E V = 1) ∧ (Module.finrank E V = 2 → Module.finrank ℚ V = 2 * Module.finrank ℚ E ∧ Even (Module.finrank ℚ V)) := by sorry

end OMA.S_mo_485280
