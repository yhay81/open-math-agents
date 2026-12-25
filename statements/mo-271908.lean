import Mathlib

/-!
# Unipotent Monodromy Operators: Explicit Inverse and Unique Eigenvalue `1`

Source: https://mathoverflow.net/questions/271908 (question body on Kawamata's
unipotent reduction condition requiring local monodromies `T` to be unipotent).

For any field `K`, `K`-vector space `V`, and endomorphism `T : Module.End K V`
that is unipotent (`∃ m : ℕ, 1 ≤ m ∧ (T - 1) ^ m = 0`):
1. Invertibility: `T` has an explicit two-sided polynomial inverse
   `S := ∑ j ∈ Finset.range m, (-(T - 1)) ^ j` (`T * S = 1` and `S * T = 1`,
   the truncated geometric series for `(1 + N)⁻¹`!).
2. Unique eigenvalue `1`: if `v : V` is nonzero and `T v = λ • v`, then `λ = 1`!
3. Closure under integer powers: for `T` unipotent (`(T - 1)^m = 0`), every
   natural power `T ^ k` is again unipotent (`(T^k - 1)^m = 0`).

What is not formalized: Kawamata's unipotent reduction theorem for higher-dimensional
families or semistable reduction in dimension `> 1`.

Credit: @yhay81
-/

namespace OMA.S_mo_271908

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (m : ℕ), 1 ≤ m → (T - 1) ^ m = 0 → (∃ S : Module.End K V, T * S = 1 ∧ S * T = 1) ∧ (∀ (lam : K) (v : V), v ≠ 0 → T v = lam • v → lam = 1) ∧ (∀ k : ℕ, (T ^ k - 1) ^ m = 0) := by sorry

end OMA.S_mo_271908
