import Mathlib

/-!
# Recovering `ℓ`-adic Cohomology and Profinite Limits from `ℚ/ℤ` (MO 366773)

Source: https://mathoverflow.net/q/366773
Claims live in Comments QC[0], QC[6], and QC[7]:
- Comment QC[0] (Will Sawin): for an elliptic curve `X` over `ℂ`, `R^i Γ(X_ét, ℤ)` is
  `ℤ, 0, (ℚ/ℤ)², ℚ/ℤ` for `i = 0, 1, 2, 3` (and `0` for `i ≥ 4`), and one recovers the
  `ℤ/ℓ^n`-cohomology (and hence `ℓ`-adic cohomology) via the exact sequence associated with
  multiplication by `ℓ^n`.
- Comment QC[6]: étale cohomology with `ℤ`-coefficients is essentially a shift of the `ℚ/ℤ`-one,
  so its torsion decomposes across all primes `ℓ`.
- Comment QC[7] (Denis Nardin): the profinite completion is precisely the product of the `ℓ`-adic
  cohomologies over all primes `ℓ`.

Conventions mapped to Mathlib:
- Represent `ℚ/ℤ` as `AddCircle (1 : ℚ)`.
- For each `m : ℕ` with `0 < m`, define `mulByHom m : AddCircle (1 : ℚ) →+ AddCircle (1 : ℚ)`
  by `x ↦ m • x`, and `torsionMap m : ZMod m →+ AddCircle (1 : ℚ)` sending `k : ℤ` to
  `((k : ℚ) / (m : ℚ) : AddCircle (1 : ℚ))` via `ZMod.lift`.
- Define the `ℓ`-adic inverse limit `invLimTorsion ℓ` of the `ℓ^n`-torsion subgroups
  `ker (mulByHom (ℓ ^ n))` along multiplication by `ℓ`, the `ℓ`-adic inverse limit
  `invLimZMod ℓ` of `ZMod (ℓ ^ n)` along `ZMod.castHom`, and the full profinite torsion inverse
  limit `invLimAllTorsion` of `ker (mulByHom m)` over all `m : ℕ+` ordered by divisibility
  along `x ↦ (M / m) • x`.
- We prove:
  1. **Short exact sequence** `0 → ZMod m → ℚ/ℤ —×m→ ℚ/ℤ → 0` for every `m > 0`:
     `torsionMap m` is injective, `mulByHom m` is surjective, and
     `(torsionMap m).range = (mulByHom m).ker`.
  2. **Compatibility with transition maps**: for `m > 0`, `d > 0`, and `x : ZMod (m * d)`,
     `d • torsionMap (m * d) x = torsionMap m (ZMod.castHom (dvd_mul_right m d) (ZMod m) x)`.
  3. **Elliptic curve cohomology recovery** from `(ℤ, 0, (ℚ/ℤ)², ℚ/ℤ, 0)`:
     for every `m > 0`, the universal-coefficient pieces `H^i / m H^i` and `H^{i+1}[m]` yield
     `ℤ / mℤ ≃+ ZMod m`, `((ℚ/ℤ)²)[m] ≃+ ZMod m × ZMod m`, `(ℚ/ℤ)² / m(ℚ/ℤ)² ≃+ PUnit`,
     `(ℚ/ℤ)[m] ≃+ ZMod m`, and `(ℚ/ℤ) / m(ℚ/ℤ) ≃+ PUnit`.
  4. **`ℓ`-adic inverse limit identification**: for every prime `ℓ`,
     `Nonempty (invLimTorsion ℓ ≃+ invLimZMod ℓ)`.
  5. **Primary decomposition and profinite product splitting**: for coprime `m₁, m₂ > 0`,
     `Nonempty ((mulByHom (m₁ * m₂)).ker ≃+ (mulByHom m₁).ker × (mulByHom m₂).ker)`, and globally
     `Nonempty (invLimAllTorsion ≃+ ∀ p : Nat.Primes, invLimTorsion p.1)`.

What is not stated: the comparison theorem identifying `R^i Γ(X_ét, ℤ)` for a complex elliptic
curve with `(ℤ, 0, (ℚ/ℤ)², ℚ/ℤ)`, derived `ℓ`-completion of complexes, or cup-product/Massey
structures.

Credit: @yhay81
-/

namespace OMA.S_mo_366773

/-- Multiplication by `m : ℕ` as an additive endomorphism of `ℚ/ℤ = AddCircle (1 : ℚ)`. -/
def mulByHom (m : ℕ) : AddCircle (1 : ℚ) →+ AddCircle (1 : ℚ) :=
  nsmulAddMonoidHom m

/-- Canonical embedding `ℤ/mℤ →+ ℚ/ℤ` sending `k ↦ k/m mod 1` (zero if `m = 0`). -/
noncomputable def torsionMap (m : ℕ) : ZMod m →+ AddCircle (1 : ℚ) :=
  if hm : 0 < m then
    ZMod.lift m
      ⟨{ toFun := fun k : ℤ => (((k : ℚ) / (m : ℚ)) : AddCircle (1 : ℚ))
         map_zero' := by simp
         map_add' := fun a b => by
           push_cast
           rw [add_div]
           rfl }, by
        change (((m : ℤ) : ℚ) / (m : ℚ) : AddCircle (1 : ℚ)) = 0
        have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
        rw [Int.cast_natCast, div_self hm']
        exact AddCircle.coe_period (1 : ℚ)⟩
  else 0

/-- Inverse limit of `(ℚ/ℤ)[ℓ^n]` along multiplication by `ℓ`. -/
def invLimTorsion (l : ℕ) : Type :=
  { f : ∀ n : ℕ, (mulByHom (l ^ n)).ker //
      ∀ n : ℕ, l • (f (n + 1)).1 = (f n).1 }

instance (l : ℕ) : Zero (invLimTorsion l) where
  zero := ⟨0, fun _ => smul_zero l⟩

instance (l : ℕ) : Add (invLimTorsion l) where
  add f g := ⟨f.1 + g.1, fun n => by
    change l • ((f.1 (n + 1)).1 + (g.1 (n + 1)).1) = (f.1 n).1 + (g.1 n).1
    rw [smul_add, f.2 n, g.2 n]⟩

instance (l : ℕ) : Neg (invLimTorsion l) where
  neg f := ⟨-f.1, fun n => by
    change l • (-(f.1 (n + 1)).1) = -(f.1 n).1
    rw [smul_neg, f.2 n]⟩

instance (l : ℕ) : AddCommGroup (invLimTorsion l) where
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Inverse limit of `ZMod (ℓ^n)` along the canonical reduction maps `ZMod.castHom`. -/
def invLimZMod (l : ℕ) : Type :=
  { g : ∀ n : ℕ, ZMod (l ^ n) //
      ∀ n : ℕ, ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) (g (n + 1)) = g n }

instance (l : ℕ) : Zero (invLimZMod l) where
  zero := ⟨0, fun _ => map_zero _⟩

instance (l : ℕ) : Add (invLimZMod l) where
  add f g := ⟨f.1 + g.1, fun n => by
    change ZMod.castHom _ _ (f.1 (n + 1) + g.1 (n + 1)) = f.1 n + g.1 n
    rw [map_add, f.2 n, g.2 n]⟩

instance (l : ℕ) : Neg (invLimZMod l) where
  neg f := ⟨-f.1, fun n => by
    change ZMod.castHom _ _ (-(f.1 (n + 1))) = -(f.1 n)
    rw [map_neg, f.2 n]⟩

instance (l : ℕ) : AddCommGroup (invLimZMod l) where
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Full profinite inverse limit of `(ℚ/ℤ)[m]` over all `m : ℕ+` along `x ↦ (M / m) • x`. -/
def invLimAllTorsion : Type :=
  { f : ∀ m : ℕ+, (mulByHom m.1).ker //
      ∀ m M : ℕ+, m.1 ∣ M.1 → (M.1 / m.1) • (f M).1 = (f m).1 }

instance : Zero invLimAllTorsion where
  zero := ⟨0, fun _ _ _ => smul_zero _⟩

instance : Add invLimAllTorsion where
  add f g := ⟨f.1 + g.1, fun m M h => by
    change (M.1 / m.1) • ((f.1 M).1 + (g.1 M).1) = (f.1 m).1 + (g.1 m).1
    rw [smul_add, f.2 m M h, g.2 m M h]⟩

instance : Neg invLimAllTorsion where
  neg f := ⟨-f.1, fun m M h => by
    change (M.1 / m.1) • (-(f.1 M).1) = -(f.1 m).1
    rw [smul_neg, f.2 m M h]⟩

instance : AddCommGroup invLimAllTorsion where
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The short exact sequence `0 → ℤ/mℤ → ℚ/ℤ —×m→ ℚ/ℤ → 0`, its compatibility with transition maps,
the elliptic-curve `ℤ/mℤ`-cohomology recovery from `(ℤ, 0, (ℚ/ℤ)², ℚ/ℤ, 0)`, the `ℓ`-adic
inverse-limit equivalence, primary splitting, and profinite splitting as `∏_ℓ lim_n (ℚ/ℤ)[ℓ^n]`. -/
theorem main : (∀ m : ℕ, 0 < m → Function.Injective (torsionMap m) ∧ Function.Surjective (mulByHom m) ∧ (torsionMap m).range = (mulByHom m).ker) ∧ (∀ m d : ℕ, 0 < m → 0 < d → ∀ x : ZMod (m * d), d • torsionMap (m * d) x = torsionMap m (ZMod.castHom (dvd_mul_right m d) (ZMod m) x)) ∧ (∀ m : ℕ, 0 < m → Nonempty ((ℤ ⧸ (nsmulAddMonoidHom m : ℤ →+ ℤ).range) ≃+ ZMod m) ∧ Nonempty ((nsmulAddMonoidHom m : (AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) →+ (AddCircle (1 : ℚ) × AddCircle (1 : ℚ))).ker ≃+ ZMod m × ZMod m) ∧ Nonempty (((AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) ⧸ (nsmulAddMonoidHom m : (AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) →+ (AddCircle (1 : ℚ) × AddCircle (1 : ℚ))).range) ≃+ PUnit) ∧ Nonempty ((mulByHom m).ker ≃+ ZMod m) ∧ Nonempty ((AddCircle (1 : ℚ) ⧸ (mulByHom m).range) ≃+ PUnit)) ∧ (∀ l : ℕ, Nat.Prime l → Nonempty (invLimTorsion l ≃+ invLimZMod l)) ∧ (∀ m₁ m₂ : ℕ, 0 < m₁ → 0 < m₂ → Nat.Coprime m₁ m₂ → Nonempty ((mulByHom (m₁ * m₂)).ker ≃+ (mulByHom m₁).ker × (mulByHom m₂).ker)) ∧ Nonempty (invLimAllTorsion ≃+ ∀ p : Nat.Primes, invLimTorsion p.1) := by sorry

end OMA.S_mo_366773
