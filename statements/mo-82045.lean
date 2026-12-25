import Mathlib

/-!
# Unit Group of `K((t))` and Beauville–Laszlo Double Cosets for `ℙ¹` (MO 82045)

Source: https://mathoverflow.net/q/82045
Claims live in the Question body and Comment QC[0]:
- Comment QC[0]: `𝔾_m(ℂ((t)))` decomposes as `ℤ` times an infinite-dimensional affine space
  (`K((t))ˣ ≃* ℤ × Kˣ × (1 + t K[[t]])`, with `1 + t K[[t]]` in explicit bijection with `ℕ → K`).
- Question body: under the Beauville–Laszlo gluing description of line bundles on `ℙ¹_K` from
  the formal disk `Spec K[[t]]`, the complement `Spec K[t⁻¹]`, and the punctured formal disk
  `Spec K((t))`, line bundles correspond to the double coset space
  `K[t⁻¹]ˣ \ K((t))ˣ / K[[t]]ˣ ≅ ℤ` (via valuation / `c₁`), and the degree-`0` class is unique
  (all `c₁ = 0` line bundles trivialize simultaneously on the formal disk and `𝔸¹`).

Conventions mapped to Mathlib:
- Work over an arbitrary field `K : Type u`.
- Model `K((t))` as `LaurentSeries K` (= `HahnSeries ℤ K`), `K[[t]]` as `PowerSeries K`, and
  the canonical embedding `LaurentSeries.ofPowerSeries : PowerSeries K →+* LaurentSeries K`.
- Define the subgroup of formal-disk units `diskUnits K : Subgroup (LaurentSeries K)ˣ` as the
  range of `Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom` (equivalently, units of
  valuation `order = 0`).
- Define the principal-unit subgroup `onePlusTUnits K := { u : (PowerSeries K)ˣ // PowerSeries.constantCoeff u.1 = 1 }`.
- Model `K[t⁻¹]ˣ` as the range of `algebraMap K (LaurentSeries K)` (since `K[t⁻¹]ˣ = Kˣ` for a
  field `K`), and define the double-coset quotient `BLPic K` of `(LaurentSeries K)ˣ` modulo
  left multiplication by `Kˣ` and right multiplication by `diskUnits K`.
- We prove for every field `K : Type u`:
  1. `Nonempty ((LaurentSeries K)ˣ ≃* Multiplicative ℤ × (PowerSeries K)ˣ)` (via valuation
     `f ↦ (f.1.order, t^{-f.1.order} * f.1)`).
  2. `Nonempty ((PowerSeries K)ˣ ≃* Kˣ × onePlusTUnits K)` (via `u ↦ (u(0), u(0)⁻¹ * u)`).
  3. `Nonempty ((LaurentSeries K)ˣ ≃* Multiplicative ℤ × Kˣ × onePlusTUnits K)`.
  4. `Nonempty (onePlusTUnits K ≃ (ℕ → K))` (realizing `1 + t K[[t]]` as `𝔸^∞(K)`).
  5. `Nonempty (BLPic K ≃ ℤ)` (and in particular every unit of valuation `0` lies in the
     trivial Beauville–Laszlo double coset!).

What is not stated: the Beauville–Laszlo gluing theorem for arbitrary non-abelian `G` or
higher-genus curves, or the factorization-homology computation of `H_*(Bun_G)`.

Credit: @yhay81
-/

namespace OMA.S_mo_82045

universe u

/-- Principal units `1 + t K[[t]]` as a subgroup of `(PowerSeries K)ˣ`. -/
def onePlusTSubgroup (K : Type u) [Field K] : Subgroup (PowerSeries K)ˣ where
  carrier := { u | PowerSeries.constantCoeff (u : PowerSeries K) = 1 }
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff ((a : PowerSeries K) * (b : PowerSeries K)) = 1
    rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    have h : PowerSeries.constantCoeff ((a : PowerSeries K) * ((a⁻¹ : (PowerSeries K)ˣ) : PowerSeries K)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, ha, one_mul] at h
    exact h

/-- Formal-disk unit subgroup `K[[t]]ˣ ≤ K((t))ˣ`. -/
noncomputable def diskUnits (K : Type u) [Field K] : Subgroup (LaurentSeries K)ˣ :=
  (Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom).range

/-- Double-coset relation on `K((t))ˣ` for `Kˣ \ K((t))ˣ / K[[t]]ˣ` (Beauville–Laszlo `Pic(ℙ¹)`). -/
def blRel (K : Type u) [Field K] (f g : (LaurentSeries K)ˣ) : Prop :=
  ∃ (c : Kˣ) (u : diskUnits K),
    f = (Units.map (algebraMap K (LaurentSeries K)).toMonoidHom c) * g * u.1

def blSetoid (K : Type u) [Field K] : Setoid (LaurentSeries K)ˣ where
  r := blRel K
  iseqv :=
    { refl := fun f => ⟨1, 1, by simp⟩
      symm := fun {f g} ⟨c, u, h⟩ => ⟨c⁻¹, u⁻¹, by
        rw [h, map_inv, Subgroup.coe_inv]; group⟩
      trans := fun {f g h} ⟨c₁, u₁, h1⟩ ⟨c₂, u₂, h2⟩ =>
        ⟨c₁ * c₂, u₂ * u₁, by
          rw [h1, h2, map_mul, Subgroup.coe_mul]; group⟩ }

/-- The Beauville–Laszlo double coset space `Kˣ \ K((t))ˣ / K[[t]]ˣ`. -/
def BLPic (K : Type u) [Field K] : Type u :=
  Quotient (blSetoid K)

/-- For every field `K`, `K((t))ˣ ≃* ℤ × K[[t]]ˣ ≃* ℤ × Kˣ × (1 + t K[[t]])`,
`1 + t K[[t]] ≃ (ℕ → K)`, and the Beauville–Laszlo quotient `BLPic K` is in bijection with `ℤ`,
with every order-`0` unit lying in the trivial class. -/
theorem main : ∀ (K : Type u) [Field K], Nonempty ((LaurentSeries K)ˣ ≃* Multiplicative ℤ × (PowerSeries K)ˣ) ∧ Nonempty ((PowerSeries K)ˣ ≃* Kˣ × ↥(onePlusTSubgroup K)) ∧ Nonempty ((LaurentSeries K)ˣ ≃* Multiplicative ℤ × Kˣ × ↥(onePlusTSubgroup K)) ∧ Nonempty (↥(onePlusTSubgroup K) ≃ (ℕ → K)) ∧ Nonempty (BLPic K ≃ ℤ) ∧ (∀ f : (LaurentSeries K)ˣ, (f : LaurentSeries K).order = 0 → Quotient.mk (blSetoid K) f = Quotient.mk (blSetoid K) 1) := by sorry

end OMA.S_mo_82045
