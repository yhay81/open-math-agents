import Mathlib

/-!
# `ℚ`-Cartier Weil Divisors: Torsion in `Cl(X) / Pic(X)` and Non-`ℚ`-Cartier Witness

Source: https://mathoverflow.net/questions/127789 (question body on adjunction
when a Weil divisor `K_X + S` fails to be `ℚ`-Cartier on a normal variety).

1. `ℚ`-Cartier subgroup: for any additive commutative group `Cl` (Weil divisor
   classes) and subgroup `Pic ≤ Cl` (Cartier classes), define a class `D ∈ Cl`
   to be `ℚ`-Cartier if `∃ n : ℕ, 1 ≤ n ∧ (n : ℕ) • D ∈ Pic`. Then:
   - `D` is `ℚ`-Cartier iff its image `[D] ∈ Cl ⧸ Pic` is torsion
     (`∃ n : ℕ, 1 ≤ n ∧ n • QuotientAddGroup.mk D = 0`).
   - The `ℚ`-Cartier classes form an `AddSubgroup Cl` containing `Pic`.
   - Every Weil divisor is `ℚ`-Cartier iff `Cl ⧸ Pic` is a torsion group.
2. Concrete non-`ℚ`-Cartier witness: for `Cl = ℤ` and `Pic = ⊥` (modeling the
   3-fold ordinary double point `xy - zw = 0`, where `Cl(X) = ℤ` and `Pic(X) = 0`),
   the prime Weil divisor `1 : ℤ` is **not** `ℚ`-Cartier (`∀ n ≥ 1, n • 1 ≠ 0`),
   whereas for `Cl = ℤ`, `Pic = 2ℤ` (modeling the quadric cone `xy = z²`),
   every Weil divisor **is** `ℚ`-Cartier (`2 • D ∈ 2ℤ`!).

What is not formalized: Kollár's different `Diff(0)` for adjunction on normal
varieties in positive characteristic.

Credit: @yhay81
-/

namespace OMA.S_mo_127789

theorem main : (∀ (Cl : Type) [AddCommGroup Cl] (Pic : AddSubgroup Cl), (∀ D : Cl, (∃ n : ℕ, 1 ≤ n ∧ n • D ∈ Pic) ↔ (∃ n : ℕ, 1 ≤ n ∧ n • (QuotientAddGroup.mk D : Cl ⧸ Pic) = 0)) ∧ (∃ Q : AddSubgroup Cl, Pic ≤ Q ∧ ∀ D : Cl, D ∈ Q ↔ ∃ n : ℕ, 1 ≤ n ∧ n • D ∈ Pic)) ∧ (¬ ∃ n : ℕ, 1 ≤ n ∧ n • (1 : ℤ) ∈ (⊥ : AddSubgroup ℤ)) ∧ (∀ D : ℤ, ∃ n : ℕ, 1 ≤ n ∧ n • D ∈ (AddSubgroup.zmultiples (2 : ℤ))) := by sorry

end OMA.S_mo_127789
