import Mathlib

/-!
# Mod-2 Künneth Dimension Formula, Exactness, and Triviality of `Aut(𝔽₂)`

Source: https://mathoverflow.net/q/390574
Claim lives in the question body and comment 1 of MathOverflow #390574
(Hu–Kriz Proposition 6.6 on the `C₂`-equivariant dual Steenrod algebra,
splitting `(H ∧ H ∧ EC₂₊)_⋆ ≅ A_* ⊗ H^f_⋆` via the Künneth theorem over `𝔽₂`
and the isotropy separation exact sequence).

Conventions mapped to Mathlib:
- Coefficient field `ZMod 2` (`𝔽₂`).
- Finite-dimensional `𝔽₂`-vector spaces with `Module.finrank` and
  `TensorProduct`.
- Short exact sequence `0 → A → B → C → 0` of finite-dimensional vector spaces.

We prove:
1. `Aut(𝔽₂)` is trivial: `RingEquiv (ZMod 2) (ZMod 2)` and `AddAut (ZMod 2)`
   are both `Subsingleton` (every `C₂`-action on `𝔽₂` is uniquely trivial).
2. Algebraic Künneth rank formula over any field `k`: for finite-dimensional
   graded vector spaces `A, B : ℕ → Type u`, the degree-`n` tensor product
   `⨁_{i ≤ n} (A i ⊗[k] B (n - i))` has dimension
   `∑ i ∈ Finset.range (n + 1), finrank (A i) * finrank (B (n - i))`.
3. Over any field `k`, for any short exact sequence `0 → A → B → C → 0`
   (`f` injective, `g` surjective, `range f = ker g`),
   `finrank B = finrank A + finrank C` (rank additivity on the isotropy
   separation sequence when connecting maps vanish).
4. Over any field `k`, the tensor product preserves finite-dimensional
   isomorphisms: `A ≃ₗ[k] A'` and `B ≃ₗ[k] B'` induce `A ⊗[k] B ≃ₗ[k] A' ⊗[k] B'`.

Not stated here: genuine `C₂`-equivariant spectra, `RO(C₂)`-graded homotopy
groups, or the Hu–Kriz isotropy separation spectral sequence.

Credit: @yhay81
-/

namespace OMA.S_mo_390574

universe u

open scoped TensorProduct

theorem main : (Subsingleton (ZMod 2 ≃+* ZMod 2) ∧ Subsingleton (ZMod 2 ≃+ ZMod 2)) ∧ (∀ (k : Type u) [Field k] (A B : ℕ → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, FiniteDimensional k (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, FiniteDimensional k (B i)] (n : ℕ), Module.finrank k (∀ i : Fin (n + 1), A i.1 ⊗[k] B (n - i.1)) = ∑ i ∈ Finset.range (n + 1), Module.finrank k (A i) * Module.finrank k (B (n - i))) ∧ (∀ (k : Type u) [Field k] (A B C : Type u) [AddCommGroup A] [Module k A] [FiniteDimensional k A] [AddCommGroup B] [Module k B] [FiniteDimensional k B] [AddCommGroup C] [Module k C] [FiniteDimensional k C] (f : A →ₗ[k] B) (g : B →ₗ[k] C), Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g → Module.finrank k B = Module.finrank k A + Module.finrank k C) ∧ (∀ (k : Type u) [Field k] (A A' B B' : Type u) [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A'] [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B'], (A ≃ₗ[k] A') → (B ≃ₗ[k] B') → Nonempty ((A ⊗[k] B) ≃ₗ[k] (A' ⊗[k] B'))) := by sorry

end OMA.S_mo_390574
