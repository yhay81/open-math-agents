import Mathlib

/-!
# Extended Tropical Semiring `ℝ ∪ {∞}` and Pushforward of Balanced Cycles

Source: https://mathoverflow.net/questions/135559 (question body on Chow rings
of extended tropicalizations `Trop(Y)` of toric varieties).

1. Extended tropical semiring on `WithTop ℝ` (the extended tropicalization of
   `𝔸¹`, compactifying `ℝ` by `∞ = ⊤`) with tropical addition `a ⊕ b := min a b`
   and tropical multiplication `a ⊗ b := a + b`:
   - `⊕` is commutative, associative, idempotent (`min a a = a`), with identity `⊤`.
   - `⊗` is commutative, associative, with identity `0` and annihilator `⊤`.
   - Left distributivity: `a + min b c = min (a + b) (a + c)`.
2. Balancing preservation under tropical linear pushforward: for any finite set
   of rays `v : ι → (Fin n → ℝ)` with integer weights `w : ι → ℤ` satisfying
   the balancing condition `∑ i ∈ S, w i • v i = 0`, every linear map
   `L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)` preserves balancing:
   `∑ i ∈ S, w i • L (v i) = 0`.

What is not formalized: defining Chow groups or intersection products on
extended tropicalizations of arbitrary toric varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_135559

theorem main : (∀ a b c : WithTop ℝ, min a b = min b a ∧ min (min a b) c = min a (min b c) ∧ min a a = a ∧ min a ⊤ = a ∧ a + 0 = a ∧ a + ⊤ = ⊤ ∧ a + min b c = min (a + b) (a + c)) ∧ (∀ (n m : ℕ) (S : Finset ℕ) (w : ℕ → ℤ) (v : ℕ → Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)), ∑ i ∈ S, w i • v i = 0 → ∑ i ∈ S, w i • L (v i) = 0) := by sorry

end OMA.S_mo_135559
