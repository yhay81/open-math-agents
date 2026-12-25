import Mathlib

/-!
# Punctured projective plane: Pic(X) = Z yet H^1(X, O_X) is infinite-dimensional

Source: https://mathoverflow.net/q/228327
Location: comment by Olivier Benoist on the question.

Comment statement:
The question asserts that for a smooth variety X with Pic(X) = Z, one obtains
H^1(X, O_X) = 0. Olivier Benoist comments that this argument does not suffice:
if X is P^2 with one point removed, then Pic(X) = Z, yet H^1(X, O_X) is
nonzero and in fact infinite-dimensional.

Formalization conventions:
Let k be any field. Write X = P^2_k \ {[0:0:1]}, covered by the two standard
affine open subsets U_0 = D_+(x_0) = Spec k[x_1/x_0, x_2/x_0] and
U_1 = D_+(x_1) = Spec k[x_0/x_1, x_2/x_1], with affine intersection
U_0 ∩ U_1 = D_+(x_0 x_1) = Spec k[x_0/x_1, x_1/x_0, x_2/x_0].
Putting t = x_0/x_1 and u = x_2/x_0, we identify O(U_0 ∩ U_1) with
AddMonoidAlgebra k (Z x N) via (a, b) |-> t^a u^b, so that:
- chart0 = O(U_0) = k[t^{-1}, u] = Algebra.adjoin k {t^{-1}, u},
- chart1 = O(U_1) = k[t, t*u] = Algebra.adjoin k {t, t*u}.
Since U_0, U_1, and U_0 ∩ U_1 are affine with U_0 ≅ U_1 ≅ A^2_k (hence
Pic(U_0) = Pic(U_1) = 0 and H^i = 0 for i > 0), the Cech complex of {U_0, U_1}
computes:
- H^0(X, O_X) = chart0 ∩ chart1 (shown equal to the scalars bottom),
- H^1(X, O_X) = O(U_0 ∩ U_1) / (chart0 + chart1) (shown nontrivial and not
  finite-dimensional over k),
- Pic(X) = H^1(X, O_X^*) = O(U_0 ∩ U_1)^* / (O(U_0)^* * O(U_1)^*)
  (shown multiplicatively isomorphic to Multiplicative Z).

Not formalized: the main MO question about moduli spaces M^s(r) of stable
vector bundles with trivial determinant on a curve. We also do not invoke
Mathlib scheme cohomology directly; the affine Cech realization above is used.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_228327

/-- Ring of regular functions on U_0 ∩ U_1 = D_+(x_0 x_1) ⊆ P^2_k,
identified with k[t, t^{-1}, u] where t = x_0/x_1 and u = x_2/x_0. -/
abbrev OverlapRing (k : Type u) [CommRing k] : Type u :=
  AddMonoidAlgebra k (ℤ × ℕ)

/-- Generator t^a u^b in OverlapRing k. -/
noncomputable def mon (k : Type u) [CommRing k] (a : ℤ) (b : ℕ) : OverlapRing k :=
  AddMonoidAlgebra.single (a, b) 1

/-- O(U_0) = k[x_1/x_0, x_2/x_0] = k[t^{-1}, u] inside OverlapRing k. -/
noncomputable def chart0 (k : Type u) [CommRing k] : Subalgebra k (OverlapRing k) :=
  Algebra.adjoin k {mon k (-1) 0, mon k 0 1}

/-- O(U_1) = k[x_0/x_1, x_2/x_1] = k[t, t u] inside OverlapRing k. -/
noncomputable def chart1 (k : Type u) [CommRing k] : Subalgebra k (OverlapRing k) :=
  Algebra.adjoin k {mon k 1 0, mon k 1 1}

/-- Image of the Cech differential O(U_0) × O(U_1) -> O(U_0 ∩ U_1). -/
noncomputable def cechBdry (k : Type u) [CommRing k] : Submodule k (OverlapRing k) :=
  (chart0 k).toSubmodule ⊔ (chart1 k).toSubmodule

/-- First Cech cohomology H^1(X, O_X) = O(U_0 ∩ U_1) / (O(U_0) + O(U_1)). -/
abbrev CechH1 (k : Type u) [CommRing k] : Type u :=
  OverlapRing k ⧸ cechBdry k

/-- Subgroup of units of OverlapRing k that lie (with their inverses) in S. -/
def subalgebraUnits {k : Type u} [CommRing k]
    (S : Subalgebra k (OverlapRing k)) : Subgroup (OverlapRing k)ˣ where
  carrier := {v | (v : OverlapRing k) ∈ S ∧ ((v⁻¹ : (OverlapRing k)ˣ) : OverlapRing k) ∈ S}
  mul_mem' ha hb := ⟨S.mul_mem ha.1 hb.1, by rw [mul_inv_rev]; exact S.mul_mem hb.2 ha.2⟩
  one_mem' := ⟨S.one_mem, by rw [inv_one]; exact S.one_mem⟩
  inv_mem' ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

/-- Cech Picard group H^1(X, O_X^*) = O(U_0 ∩ U_1)^* / (O(U_0)^* * O(U_1)^*). -/
abbrev CechPic (k : Type u) [CommRing k] : Type u :=
  (OverlapRing k)ˣ ⧸ (subalgebraUnits (chart0 k) ⊔ subalgebraUnits (chart1 k))

theorem main : ∀ (k : Type u) [Field k], chart0 k ⊓ chart1 k = ⊥ ∧ Nontrivial (CechH1 k) ∧ ¬ Module.Finite k (CechH1 k) ∧ Nonempty (CechPic k ≃* Multiplicative ℤ) := by sorry

end OMA.S_mo_228327
