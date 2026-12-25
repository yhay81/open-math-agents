import Mathlib

/-!
# Anticanonical Tower Model: Compatible `ℤ/pⁿℤ` Systems and `ℤ_[p]`

Source: https://mathoverflow.net/questions/319664 (question body on Scholze's
anticanonical tower and projective limits of `pⁿ`-torsion trivializations).

1. Compatibility of `PadicInt.toZModPow`: for every prime `p`, `n : ℕ`, and
   `x : ℤ_[p]`, reducing `toZModPow (n + 1) x : ZMod (p^(n+1))` along
   `ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))` yields
   `toZModPow n x`.
2. Uniqueness (Hausdorff / separation of the limit): two elements `x, y : ℤ_[p]`
   that agree modulo `p^n` for all `n : ℕ` (`∀ n, toZModPow n x = toZModPow n y`)
   must be equal (`x = y`).
3. `p`-torsion-freeness of `ℤ_[p]`: `(p : ℤ_[p]) * x = 0 → x = 0` (and
   `∀ n, (p : ℤ_[p]) ^ n * x = 0 → x = 0`).

What is not formalized: Scholze's perfectoid anticanonical tower of modular
curves over `Spf(ℤ_p^cycl)` and its moduli interpretation.

Credit: @yhay81
-/

namespace OMA.S_mo_319664

theorem main : ∀ (p : ℕ) [Fact p.Prime], (∀ (n : ℕ) (x : ℤ_[p]), ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (PadicInt.toZModPow (n + 1) x) = PadicInt.toZModPow n x) ∧ (∀ (x y : ℤ_[p]), (∀ n : ℕ, PadicInt.toZModPow n x = PadicInt.toZModPow n y) → x = y) ∧ (∀ (n : ℕ) (x : ℤ_[p]), (p : ℤ_[p]) ^ n * x = 0 → x = 0) := by sorry

end OMA.S_mo_319664
