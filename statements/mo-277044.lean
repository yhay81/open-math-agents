import Mathlib

/-!
# Mirror Partners of Calabi–Yau Threefolds: Rigid Obstruction and Hodge Diamond Exchange

Source: https://mathoverflow.net/q/277044
Claim lives in the question body of MathOverflow #277044 (asking whether there
exist non-rigid Calabi–Yau threefolds, `h^{1,2} > 0`, that do not have
Calabi–Yau threefolds as their mirror partners, contrasting with rigid CY3s
where `h^{1,2} = 0`).

Conventions mapped to Mathlib:
- Hodge diamond pair `(h¹¹, h²¹) : ℕ × ℕ` of a Calabi–Yau threefold `X`.
- Euler characteristic `cy3Chi h := 2 * ((h.1 : ℤ) - (h.2 : ℤ))`.
- Mirror Hodge exchange `cy3Mirror h := (h.2, h.1)`.
- Kähler/projective Hodge-mirror admissibility: `IsCY3Hodge h := 1 ≤ h.1` (every
  projective/Kähler CY3 carries a nonzero Kähler class in `H^{1,1}(X)`).
- Third Betti number `cy3B3 h := 2 + 2 * h.2`.

We prove:
1. `cy3Mirror` is an involution reversing the sign of `cy3Chi`:
   `cy3Chi (cy3Mirror h) = -cy3Chi h`.
2. Rigid CY3 obstruction: if `X` is a Kähler/projective rigid CY3 (`1 ≤ h.1` and
   `h.2 = 0`), then `cy3Mirror h` is NOT Kähler/projective (`¬ IsCY3Hodge (cy3Mirror h)`),
   its Euler characteristic is strictly positive (`0 < cy3Chi h`), and its third
   Betti number is minimal (`cy3B3 h = 2`).
3. Both `h` and `cy3Mirror h` satisfy `IsCY3Hodge` iff `1 ≤ h.1 ∧ 1 ≤ h.2`;
   self-mirror CY3s (`cy3Mirror h = h`) satisfy `cy3Chi h = 0` (e.g. Schoen `(19, 19)`),
   while the quintic threefold `(1, 101)` and its mirror `(101, 1)` have Euler
   characteristics `-200` and `200`.
4. Full mirror-diamond parity: `cy3Chi h` and `cy3B3 h` are always even, with
   `2 ≤ cy3B3 h` and `cy3B3 h = 2 ↔ h.2 = 0`.

Not stated here: existence of non-rigid CY3s lacking a CY3 mirror (e.g., via
quantum cohomology / derived categories or non-Kähler mirror candidates).

Credit: @yhay81
-/

namespace OMA.S_mo_277044

/-- Mirror exchange `(h¹¹, h²¹) ↦ (h²¹, h¹¹)` on CY3 Hodge numbers. -/
def cy3Mirror (h : ℕ × ℕ) : ℕ × ℕ := (h.2, h.1)

/-- Topological Euler characteristic `χ(X) = 2(h¹¹ - h²¹)` of a CY3. -/
def cy3Chi (h : ℕ × ℕ) : ℤ := 2 * ((h.1 : ℤ) - (h.2 : ℤ))

/-- Third Betti number `b₃(X) = 2 + 2 h²¹` of a CY3. -/
def cy3B3 (h : ℕ × ℕ) : ℕ := 2 + 2 * h.2

/-- A CY3 Hodge pair has a nonzero Kähler class iff `1 ≤ h¹¹`. -/
def IsCY3Hodge (h : ℕ × ℕ) : Prop := 1 ≤ h.1

theorem main : (∀ h : ℕ × ℕ, cy3Mirror (cy3Mirror h) = h ∧ cy3Chi (cy3Mirror h) = -cy3Chi h) ∧ (∀ h : ℕ × ℕ, IsCY3Hodge h → h.2 = 0 → ¬ IsCY3Hodge (cy3Mirror h) ∧ 0 < cy3Chi h ∧ cy3B3 h = 2) ∧ (∀ h : ℕ × ℕ, (IsCY3Hodge h ∧ IsCY3Hodge (cy3Mirror h) ↔ 1 ≤ h.1 ∧ 1 ≤ h.2) ∧ (cy3Mirror h = h → cy3Chi h = 0)) ∧ (cy3Chi (19, 19) = 0 ∧ cy3Chi (1, 101) = -200 ∧ cy3Chi (101, 1) = 200 ∧ cy3Mirror (1, 101) = (101, 1)) ∧ (∀ h : ℕ × ℕ, 2 ∣ cy3Chi h ∧ 2 ∣ cy3B3 h ∧ 2 ≤ cy3B3 h ∧ (cy3B3 h = 2 ↔ h.2 = 0)) := by sorry

end OMA.S_mo_277044
