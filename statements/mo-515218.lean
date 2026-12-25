import Mathlib

/-!
# Order-1 Differential Operators and Log-Discrepancy Valuation Bounds

Source: https://mathoverflow.net/questions/515218 (question body asking whether
a regular differential operator `P` of order `r` on a klt variety satisfies
`ν(Pf) ≥ ν(f) - r A_X(ν)`, noting the order-1 case holds).

Model a valuation on a commutative `K`-algebra `A` by an `AddValuation A (WithTop ℤ)`
(so `ν(0) = ⊤`, `ν(a * b) = ν(a) + ν(b)`, `ν(a + b) ≥ min (ν a) (ν b)`) and an
order-1 differential operator by a derivation `D : Derivation K A A`.
Fix a bound `c : WithTop ℤ` (modeling the log discrepancy `A_X(ν)`). Elements
`f : A` satisfying `ν(f) ≤ ν(D f) + c` obey:
1. Closure under multiplication: if `ν(f) ≤ ν(D f) + c` and
   `ν(g) ≤ ν(D g) + c`, then `ν(f * g) ≤ ν(D (f * g)) + c` (via Leibniz's rule
   `D(f * g) = f * D g + g * D f` and the ultrametric inequality).
2. Closure under positive powers: for every `n : ℕ` (`1 ≤ n`), if
   `ν(f) ≤ ν(D f) + c`, then `ν(f ^ n) ≤ ν(D (f ^ n)) + c`.
3. Ultrametric sum bound: if `ν(f) ≤ ν(D f) + c` and `ν(g) ≤ ν(D g) + c`, then
   `min (ν f) (ν g) ≤ ν(D (f + g)) + c`.

What is not formalized: proving `ν(Pf) ≥ ν(f) - r A_X(ν)` for arbitrary klt
varieties and higher-order differential operators `r ≥ 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_515218

theorem main : ∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (ν : AddValuation A (WithTop ℤ)) (D : Derivation K A A) (c : WithTop ℤ), (∀ f g : A, ν f ≤ ν (D f) + c → ν g ≤ ν (D g) + c → ν (f * g) ≤ ν (D (f * g)) + c) ∧ (∀ (n : ℕ) (f : A), 1 ≤ n → ν f ≤ ν (D f) + c → ν (f ^ n) ≤ ν (D (f ^ n)) + c) ∧ (∀ f g : A, ν f ≤ ν (D f) + c → ν g ≤ ν (D g) + c → min (ν f) (ν g) ≤ ν (D (f + g)) + c) := by sorry

end OMA.S_mo_515218
