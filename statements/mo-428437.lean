import Mathlib

/-!
# Tamely Ramified Refinement of Serre's Mass Formula

Source: https://mathoverflow.net/q/428437
The question body states Serre's mass formula for totally ramified degree-`n`
extensions of a local field `F` with residue field size `q` and asks (Question 1
for `n = 4` and `k ∈ {1, 2, 4}`, Question 2 for general `n ≥ 1` and `k ∣ n`)
for the partial mass sum restricted to extensions with `#Aut(K/F) = k`, noting
that the tamely ramified case is elementary.

Conventions mapped to Mathlib:
- `O : Type u` is a Henselian discrete valuation ring with finite residue field
  `k = IsLocalRing.ResidueField O` of cardinality `q = Fintype.card k`,
  uniformizer `π : O` (`Irreducible π`), and fraction field `F = FractionRing O`
  (covering every finite extension of `ℚ_p`).
- `n ≥ 1` satisfies `IsUnit (n : O)` (the tamely ramified hypothesis `p ∤ n`).
- `tamePoly O π n u = X ^ n - C (algebraMap O F (u * π)) : F[X]` is irreducible
  by Eisenstein's criterion, and `K_u = AdjoinRoot (tamePoly O π n u)`.
- `tameClassEquiv` classifies `F`-algebra isomorphism classes of the extensions
  `K_u` by the quotient group `kˣ ⧸ (pow n)`, i.e.
  `Nonempty (K_u ≃ₐ[F] K_v) ↔ residue u * (residue v)⁻¹ ∈ range (powMonoidHom n)`.
- For every `u : Oˣ`:
  1. `tamePoly O π n u` is irreducible over `F`.
  2. `Fintype.card (K_u ≃ₐ[F] K_u) = Nat.gcd n (q - 1)`.
  3. The integral closure `integralClosure O K_u` admits an `O`-basis `b` indexed
     by `Fin n` whose discriminant `Algebra.discr O b` is associated to `π ^ (n - 1)`
     (i.e. `v_p(Disc(K_u / F)) = n - 1`).
- Summing `m(c) = (1 / #Aut(K_c/F)) * (1 / q^{n - 1})` over all classes
  `c ∈ kˣ ⧸ (kˣ)^n` yields `1 / q ^ (n - 1)` (Serre's mass formula), and for
  every `d : ℕ` (in particular every `d ∣ n`) the partial mass over classes with
  `#Aut(K_c/F) = d` equals `1 / q ^ (n - 1)` if `d = Nat.gcd n (q - 1)` and `0`
  otherwise; for `n = 4` and odd `q`, the masses for `k = 1, 2, 4` are evaluated
  explicitly according to `q % 4`.

Not stated: the wildly ramified case `p ∣ n` (in particular residue
characteristic `2` for `n = 4`), nor the separate proof that every totally
ramified extension of `F` of degree `n` (`p ∤ n`) is isomorphic to some `K_u`
(though `tameClassEquiv` classifies all `K_u`).

Credit: @yhay81
-/

namespace OMA.S_mo_428437

universe u

noncomputable def tamePoly (O : Type u) [CommRing O] [IsDomain O] (π : O) (n : ℕ) (u : Oˣ) :
    Polynomial (FractionRing O) :=
  Polynomial.X ^ n - Polynomial.C (algebraMap O (FractionRing O) ((u : O) * π))

abbrev TameExt (O : Type u) [CommRing O] [IsDomain O] (π : O) (n : ℕ) (u : Oˣ) : Type u :=
  AdjoinRoot (tamePoly O π n u)

noncomputable def residueUnitsHom (O : Type u) [CommRing O] [IsLocalRing O] :
    Oˣ →* (IsLocalRing.ResidueField O)ˣ :=
  Units.map (IsLocalRing.residue O).toMonoidHom

def powSubgroup (k : Type u) [Field k] (n : ℕ) : Subgroup kˣ :=
  (powMonoidHom n : kˣ →* kˣ).range

def powQuot (k : Type u) [Field k] (n : ℕ) : Type u :=
  kˣ ⧸ powSubgroup k n

theorem main : ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O] [Fintype (IsLocalRing.ResidueField O)] (π : O), Irreducible π → ∀ (n : ℕ), 1 ≤ n → IsUnit (n : O) → letI : Fintype (powQuot (IsLocalRing.ResidueField O) n) := @Fintype.ofFinite _ (@Quotient.finite _ inferInstance (QuotientGroup.leftRel (powSubgroup (IsLocalRing.ResidueField O) n))); (∀ u : Oˣ, Irreducible (tamePoly O π n u)) ∧ (∀ u v : Oˣ, Nonempty (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n v) ↔ residueUnitsHom O u * (residueUnitsHom O v)⁻¹ ∈ powSubgroup (IsLocalRing.ResidueField O) n) ∧ (∀ u : Oˣ, Nat.card (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n u) = Nat.gcd n (Fintype.card (IsLocalRing.ResidueField O) - 1)) ∧ (∀ u : Oˣ, ∃ (_ : Fact (Irreducible (tamePoly O π n u))), ∃ (b : Module.Basis (Fin n) O (integralClosure O (TameExt O π n u))), Associated (Algebra.discr O b) (π ^ (n - 1))) ∧ (∀ (rep : powQuot (IsLocalRing.ResidueField O) n → Oˣ), (∀ c, QuotientGroup.mk (s := powSubgroup (IsLocalRing.ResidueField O) n) (residueUnitsHom O (rep c)) = c) → (∑ c : powQuot (IsLocalRing.ResidueField O) n, (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) * (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ (n - 1))) = 1 / (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ (n - 1) ∧ (∀ d : ℕ, (∑ c : powQuot (IsLocalRing.ResidueField O) n, if Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) = d then (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) * (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ (n - 1)) else 0) = if d = Nat.gcd n (Fintype.card (IsLocalRing.ResidueField O) - 1) then 1 / (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ (n - 1) else 0) ∧ (n = 4 → (∑ c : powQuot (IsLocalRing.ResidueField O) n, if Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) = 1 then (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) * (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ 3) else 0) = 0 ∧ (∑ c : powQuot (IsLocalRing.ResidueField O) n, if Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) = 2 then (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) * (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ 3) else 0) = (if Fintype.card (IsLocalRing.ResidueField O) % 4 = 3 then 1 / (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ 3 else 0) ∧ (∑ c : powQuot (IsLocalRing.ResidueField O) n, if Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) = 4 then (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) * (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ 3) else 0) = (if Fintype.card (IsLocalRing.ResidueField O) % 4 = 1 then 1 / (Fintype.card (IsLocalRing.ResidueField O) : ℚ) ^ 3 else 0))) := by sorry

end OMA.S_mo_428437
