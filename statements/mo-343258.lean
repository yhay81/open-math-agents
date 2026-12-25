import Mathlib

/-!
# Truncated `p`-Divisible Groups: Torsion Orders and `p^m`-Kernel Criterion

Source: https://mathoverflow.net/questions/343258 (question body asking for
sufficient conditions for a `p`-divisible group over `ℤ_p` or `ℚ_p` to come
from an abelian variety).

Model the `n`-th truncation of an étale / constant height-`h` `p`-divisible
group by `G(n) := Fin h → ZMod (p ^ n)` (for a prime `p` and height `h : ℕ`):
1. Exact order: `Nat.card (Fin h → ZMod (p ^ n)) = p ^ (h * n)`.
2. Tower multiplicativity: `p ^ (h * m) * p ^ (h * n) = p ^ (h * (m + n))`.
3. `p^m`-torsion divisibility criterion in `ZMod (p ^ (m + n))`:
   `(p ^ m : ZMod (p ^ (m + n))) * (k : ZMod (p ^ (m + n))) = 0 ↔ p ^ n ∣ k`.

What is not formalized: polarization / duality conditions characterizing when
a `p`-divisible group over `ℤ_p` or `ℚ_p` arises from an abelian variety.

Credit: @yhay81
-/

namespace OMA.S_mo_343258

theorem main : ∀ (p h m n : ℕ), p.Prime → Nat.card (Fin h → ZMod (p ^ n)) = p ^ (h * n) ∧ p ^ (h * m) * p ^ (h * n) = p ^ (h * (m + n)) ∧ ∀ k : ℕ, (p ^ m : ZMod (p ^ (m + n))) * (k : ZMod (p ^ (m + n))) = 0 ↔ p ^ n ∣ k := by sorry

end OMA.S_mo_343258
