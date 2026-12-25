import Mathlib

/-!
# Moduli Dimension of Plane Sextics and Even/Odd Theta Characteristic Counts

Source: https://mathoverflow.net/questions/513907 (question body on the
moduli space of plane sextics with an even or an odd theta characteristic).

1. Smooth plane curves of degree `d ≥ 3`:
   - Arithmetic genus `g = (d - 1)(d - 2) / 2`.
   - `PGL₃`-moduli dimension `C(d + 2, 2) - 1 - 8`.
   - For plane sextics (`d = 6`): `g = 10`, `dim(M_sextic) = 27 - 8 = 19`,
     strictly smaller than `dim M₁₀ = 3·10 - 3 = 27` (codimension `8`).
2. Even and odd theta characteristics on a smooth genus-`g` curve:
   `even(g) := 2^{g-1}(2^g + 1)` and `odd(g) := 2^{g-1}(2^g - 1)` satisfy
   `even(g) + odd(g) = 4^g` and `even(g) - odd(g) = 2^g` for every `g ≥ 1`.
   At `g = 10`: `even(10) = 524800`, `odd(10) = 523776`, total `2^20 = 1048576`.
3. Arf-invariant count in `𝔽₂²` (base case `g = 1`): of the `4` quadratic
   refinements `q(x, y) = x y + a x + b y` (`a, b ∈ ZMod 2`), exactly `3` are
   even (`q = 0` at `≥ 3` points, `a * b = 0`) and `1` is odd (`a = b = 1`).

What is not formalized: rationality of the moduli space of plane sextics (with
or without a theta characteristic).

Credit: @yhay81
-/

namespace OMA.S_mo_513907

theorem main : (((6 - 1) * (6 - 2) / 2 = 10) ∧ (Nat.choose (6 + 2) 2 - 1 - 8 = 19) ∧ (19 < 3 * 10 - 3)) ∧ (∀ g : ℕ, 1 ≤ g → let ev : ℤ := 2 ^ (g - 1) * (2 ^ g + 1); let od : ℤ := 2 ^ (g - 1) * (2 ^ g - 1); ev + od = 4 ^ g ∧ ev - od = 2 ^ g) ∧ (2 ^ (10 - 1) * (2 ^ 10 + 1) = 524800 ∧ 2 ^ (10 - 1) * (2 ^ 10 - 1) = 523776 ∧ 524800 + 523776 = 2 ^ 20) ∧ ((Finset.univ.filter (fun p : ZMod 2 × ZMod 2 ↦ p.1 * p.2 = 0)).card = 3 ∧ (Finset.univ.filter (fun p : ZMod 2 × ZMod 2 ↦ p.1 * p.2 = 1)).card = 1) := by sorry

end OMA.S_mo_513907
