import Mathlib

/-!
# Reynolds averaging projection and invariant cycle descent over ℚ-algebras

Source: https://mathoverflow.net/q/390004 (question body).

The question recalls André's formula for algebraic cycles modulo an adequate
equivalence relation with coefficients in a `ℚ`-algebra `F`:
`Z^*_~(X)_F ≅ Z^*_~(X_{k̄})_F^{Gal(k̄/k)}`, which rests on averaging over
finite Galois groups (requiring invertibility of `|G|` in `F`).

Conventions mapped to Mathlib:
- Let `G : Type u` be a finite group (`[Group G] [Fintype G]`), `F : Type v`
  a field of characteristic zero (`[Field F] [CharZero F]`), and `M : Type w`
  an `F`-vector space with a linear `G`-action (`DistribMulAction G M`,
  `SMulCommClass G F M`).
- Define the Reynolds averaging operator
  `reynolds G F M v := ((Fintype.card G : F)⁻¹) • ∑ g : G, g • v`,
  and the fixed-point subspace `fixedSub G F M := {v : M | ∀ g : G, g • v = v}`.
- We prove:
  (1) `reynolds` is `F`-linear,
  (2) for every `v : M`, `reynolds v ∈ fixedSub G F M`,
  (3) `reynolds` fixes every `v ∈ fixedSub G F M` (hence is an idempotent
      projection `reynolds (reynolds v) = reynolds v`),
  (4) direct-sum splitting: `M` decomposes as `fixedSub ⊔ ker reynolds` with
      `fixedSub ⊓ ker reynolds = ⊥` (`IsCompl (fixedSub G F M) (LinearMap.ker (reynolds G F M))`),
  and (5) `reynolds` is `G`-equivariant: `reynolds (h • v) = reynolds v` for all `h : G`.

Not formalized: adequate equivalence relations on algebraic cycles or the
crystalline Frobenius analogue via quasisyntomic sheaves.

Credit: @yhay81
-/

namespace OMA.S_mo_390004

universe u v w

noncomputable def reynolds (G : Type u) [Group G] [Fintype G] (F : Type v) [Field F]
    (M : Type w) [AddCommGroup M] [Module F M] [DistribMulAction G M] [SMulCommClass G F M] :
    M →ₗ[F] M where
  toFun v := ((Fintype.card G : F)⁻¹) • ∑ g : G, g • v
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have hsum : (∑ g : G, g • (c • x)) = c • ∑ g : G, g • x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ smul_comm g c x
    rw [hsum, smul_comm]

def fixedSub (G : Type u) [Group G] (F : Type v) [Field F]
    (M : Type w) [AddCommGroup M] [Module F M] [DistribMulAction G M] [SMulCommClass G F M] :
    Submodule F M where
  carrier := {v : M | ∀ g : G, g • v = v}
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  smul_mem' c v hv g := by rw [smul_comm, hv g]

theorem main : ∀ {G : Type u} [Group G] [Fintype G] {F : Type v} [Field F] [CharZero F] {M : Type w} [AddCommGroup M] [Module F M] [DistribMulAction G M] [SMulCommClass G F M], (∀ (v : M) (g : G), g • reynolds G F M v = reynolds G F M v) ∧ (∀ (v : M), (∀ g : G, g • v = v) → reynolds G F M v = v) ∧ (∀ v : M, reynolds G F M (reynolds G F M v) = reynolds G F M v) ∧ (∀ (h : G) (v : M), reynolds G F M (h • v) = reynolds G F M v) ∧ IsCompl (fixedSub G F M) (LinearMap.ker (reynolds G F M)) := by sorry

end OMA.S_mo_390004
