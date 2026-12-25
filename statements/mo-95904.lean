import Mathlib

/-!
# Braid group action on the Frenkel-Khovanov canonical basis of (V_1^{⊗4})^{U_q(sl_2)}

Source: https://mathoverflow.net/q/95904
Location: question body (specifically noting the SL(2) Frenkel-Khovanov case).

Question context:
Let V be a highest weight representation of a quantum group. The r-strand braid
group acts on the space of (co)invariant tensors in V^{⊗r}, which carries
Lusztig's canonical (dual canonical) basis. The question asks how to compute
the braid group action in this basis, noting that the SL(2) case is known
(Frenkel-Khovanov).

Formalization conventions:
Let R be any commutative ring and a : R^* a unit (with quantum parameter
q = a^2 and loop parameter d = -(a^2 + a^{-2})).
We realize V_1^{⊗4} as (Fin 2 × Fin 2 × Fin 2 × Fin 2) -> R, where 0 is the
weight +1 basis vector v_0 and 1 is the weight -1 basis vector v_1.
The U_q(sl_2) action on V_1^{⊗4} is given via the coproducts
  Δ(K) = K ⊗ K,   Δ(E) = E ⊗ K + 1 ⊗ E,   Δ(F) = F ⊗ 1 + K^{-1} ⊗ F,
and the invariant submodule is Inv4 R a = {v | K v = v ∧ E v = 0 ∧ F v = 0}.
The two Temperley-Lieb / Frenkel-Khovanov canonical (crossingless matching)
basis vectors are:
  e0 = (v_0 ⊗ v_1 - a^{-2} v_1 ⊗ v_0) ⊗ (v_0 ⊗ v_1 - a^{-2} v_1 ⊗ v_0),
  e1 = v_0 ⊗ (v_0 ⊗ v_1 - a^{-2} v_1 ⊗ v_0) ⊗ v_1 - a^{-2} v_1 ⊗ (v_0 ⊗ v_1 - a^{-2} v_1 ⊗ v_0) ⊗ v_0.
The Kauffman / R-matrix operator R = a I + a^{-1} (cup ∘ cap) on V_1 ⊗ V_1
gives adjacent braid generators σ_1, σ_2, σ_3 ∈ End_R(V_1^{⊗4}) (with explicit
inverses σ_i^{-1} = a^{-1} I + a U_i).

We prove over every CommRing R and every unit a : R^*:
1. σ_1, σ_2, σ_3 are invertible, satisfy the 4-strand braid relations
   σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2, σ_2 σ_3 σ_2 = σ_3 σ_2 σ_3, σ_1 σ_3 = σ_3 σ_1,
   and satisfy the quadratic Hecke relation (σ_i - a I)(σ_i + a^{-3} I) = 0.
2. (e0, e1) is an R-basis of Inv4 R a (linearly independent over any R,
   and spanning Inv4 R a whenever 1 + a^4 is a unit, i.e., [2]_q = q + q^{-1}
   is invertible for q = a^2; this includes classical SL(2) at a = 1 in char != 2
   and generic q).
3. σ_1, σ_2, σ_3 preserve Inv4 R a, and their action on the canonical basis
   (e0, e1) is given exactly by the Frenkel-Khovanov matrices:
     σ_1 e0 = -a^{-3} e0,             σ_1 e1 = a^{-1} e0 + a e1,
     σ_2 e0 = a e0 + a^{-1} e1,       σ_2 e1 = -a^{-3} e1,
     σ_3 e0 = -a^{-3} e0,             σ_3 e1 = a^{-1} e0 + a e1.

Not formalized: higher-rank quantum groups, general r > 4, or a general direct
algorithm avoiding the tensor basis (which is what the MO question asks for).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_95904

/-- Basis index type for V_1^{⊗4} (0 = weight +1, 1 = weight -1). -/
abbrev Idx4 : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Ambient 16-dimensional representation V_1^{⊗4} over R. -/
abbrev T4 (R : Type u) : Type u := Idx4 → R

/-- Weight eigenvalue of K on a single basis vector v_i. -/
def kEig {R : Type u} [CommRing R] (a : Rˣ) (i : Fin 2) : R :=
  if i = 0 then (a : R) ^ 2 else ((a⁻¹ : Rˣ) : R) ^ 2

/-- Inverse weight eigenvalue of K^{-1} on a single basis vector v_i. -/
def kInvEig {R : Type u} [CommRing R] (a : Rˣ) (i : Fin 2) : R :=
  if i = 0 then ((a⁻¹ : Rˣ) : R) ^ 2 else (a : R) ^ 2

/-- Action of the Cartan generator K on V_1^{⊗4} via Δ^{(3)}(K) = K^{⊗4}. -/
def actK {R : Type u} [CommRing R] (a : Rˣ) (v : T4 R) : T4 R :=
  fun i => kEig a i.1 * kEig a i.2.1 * kEig a i.2.2.1 * kEig a i.2.2.2 * v i

/-- Action of E on V_1^{⊗4} via Δ(E) = E ⊗ K + 1 ⊗ E (with E v_0 = 0, E v_1 = v_0). -/
def actE {R : Type u} [CommRing R] (a : Rˣ) (v : T4 R) : T4 R :=
  fun i =>
    (if i.1 = 0 then kEig a i.2.1 * kEig a i.2.2.1 * kEig a i.2.2.2 * v (1, i.2.1, i.2.2.1, i.2.2.2) else 0) +
    (if i.2.1 = 0 then kEig a i.2.2.1 * kEig a i.2.2.2 * v (i.1, 1, i.2.2.1, i.2.2.2) else 0) +
    (if i.2.2.1 = 0 then kEig a i.2.2.2 * v (i.1, i.2.1, 1, i.2.2.2) else 0) +
    (if i.2.2.2 = 0 then v (i.1, i.2.1, i.2.2.1, 1) else 0)

/-- Action of F on V_1^{⊗4} via Δ(F) = F ⊗ 1 + K^{-1} ⊗ F (with F v_0 = v_1, F v_1 = 0). -/
def actF {R : Type u} [CommRing R] (a : Rˣ) (v : T4 R) : T4 R :=
  fun i =>
    (if i.1 = 1 then v (0, i.2.1, i.2.2.1, i.2.2.2) else 0) +
    (if i.2.1 = 1 then kInvEig a i.1 * v (i.1, 0, i.2.2.1, i.2.2.2) else 0) +
    (if i.2.2.1 = 1 then kInvEig a i.1 * kInvEig a i.2.1 * v (i.1, i.2.1, 0, i.2.2.2) else 0) +
    (if i.2.2.2 = 1 then kInvEig a i.1 * kInvEig a i.2.1 * kInvEig a i.2.2.1 * v (i.1, i.2.1, i.2.2.1, 0) else 0)

/-- Submodule of U_q(sl_2)-invariant tensors in V_1^{⊗4}. -/
def Inv4 (R : Type u) [CommRing R] (a : Rˣ) : Submodule R (T4 R) where
  carrier := {v | actK a v = v ∧ actE a v = 0 ∧ actF a v = 0}
  add_mem' {v w} hv hw := by
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · have h1 := congr_fun hv.1 i; have h2 := congr_fun hw.1 i
      simp only [actK, Pi.add_apply] at h1 h2 ⊢; rw [mul_add, h1, h2]
    · have h1 := congr_fun hv.2.1 i; have h2 := congr_fun hw.2.1 i
      simp only [actE, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2
    · have h1 := congr_fun hv.2.2 i; have h2 := congr_fun hw.2.2 i
      simp only [actF, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2
  zero_mem' := by
    refine ⟨funext fun i => by simp [actK], funext fun i => by simp [actE], funext fun i => by simp [actF]⟩
  smul_mem' r {v} hv := by
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · have h1 := congr_fun hv.1 i
      simp only [actK, Pi.smul_apply, smul_eq_mul] at h1 ⊢; linear_combination r * h1
    · have h1 := congr_fun hv.2.1 i
      simp only [actE, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      split_ifs at h1 ⊢ <;> linear_combination r * h1
    · have h1 := congr_fun hv.2.2 i
      simp only [actF, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      split_ifs at h1 ⊢ <;> linear_combination r * h1

/-- First crossingless-matching canonical basis vector e0 = cup ⊗ cup. -/
def e0 {R : Type u} [CommRing R] (a : Rˣ) : T4 R := fun i =>
  match i with
  | (0, 1, 0, 1) => 1
  | (0, 1, 1, 0) => -((a⁻¹ : Rˣ) : R) ^ 2
  | (1, 0, 0, 1) => -((a⁻¹ : Rˣ) : R) ^ 2
  | (1, 0, 1, 0) => ((a⁻¹ : Rˣ) : R) ^ 4
  | _ => 0

/-- Second crossingless-matching canonical basis vector e1 (nested cups). -/
def e1 {R : Type u} [CommRing R] (a : Rˣ) : T4 R := fun i =>
  match i with
  | (0, 0, 1, 1) => 1
  | (0, 1, 0, 1) => -((a⁻¹ : Rˣ) : R) ^ 2
  | (1, 0, 1, 0) => -((a⁻¹ : Rˣ) : R) ^ 2
  | (1, 1, 0, 0) => ((a⁻¹ : Rˣ) : R) ^ 4
  | _ => 0

/-- Temperley-Lieb operator U = cup ∘ cap on V_1 ⊗ V_1. -/
def tlPair {R : Type u} [CommRing R] (a : Rˣ) (f : Fin 2 × Fin 2 → R) : Fin 2 × Fin 2 → R
  | (0, 0) => 0
  | (1, 1) => 0
  | (0, 1) => -(a : R) ^ 2 * f (0, 1) + f (1, 0)
  | (1, 0) => f (0, 1) - ((a⁻¹ : Rˣ) : R) ^ 2 * f (1, 0)

/-- Temperley-Lieb generator U_1 = U ⊗ I ⊗ I on V_1^{⊗4}. -/
def tl1 {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R where
  toFun v i := tlPair a (fun p => v (p.1, p.2, i.2.2.1, i.2.2.2)) (i.1, i.2.1)
  map_add' v w := funext fun ⟨i1, i2, i3, i4⟩ => by
    fin_cases i1 <;> fin_cases i2 <;> simp [tlPair] <;> ring
  map_smul' r v := funext fun ⟨i1, i2, i3, i4⟩ => by
    fin_cases i1 <;> fin_cases i2 <;> simp [tlPair, smul_eq_mul] <;> ring

/-- Temperley-Lieb generator U_2 = I ⊗ U ⊗ I on V_1^{⊗4}. -/
def tl2 {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R where
  toFun v i := tlPair a (fun p => v (i.1, p.1, p.2, i.2.2.2)) (i.2.1, i.2.2.1)
  map_add' v w := funext fun ⟨i1, i2, i3, i4⟩ => by
    fin_cases i2 <;> fin_cases i3 <;> simp [tlPair] <;> ring
  map_smul' r v := funext fun ⟨i1, i2, i3, i4⟩ => by
    fin_cases i2 <;> fin_cases i3 <;> simp [tlPair, smul_eq_mul] <;> ring

/-- Temperley-Lieb generator U_3 = I ⊗ I ⊗ U on V_1^{⊗4}. -/
def tl3 {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R where
  toFun v i := tlPair a (fun p => v (i.1, i.2.1, p.1, p.2)) (i.2.2.1, i.2.2.2)
  map_add' v w := funext fun ⟨i1, i2, i3, i4⟩ => by
    fin_cases i3 <;> fin_cases i4 <;> simp [tlPair] <;> ring
  map_smul' r v := funext fun ⟨i1, i2, i3, i4⟩ => by
    fin_cases i3 <;> fin_cases i4 <;> simp [tlPair, smul_eq_mul] <;> ring

/-- Braid generator σ_1 = a I + a^{-1} U_1 on V_1^{⊗4}. -/
def sig1 {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R :=
  (a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • tl1 a

/-- Braid generator σ_2 = a I + a^{-1} U_2 on V_1^{⊗4}. -/
def sig2 {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R :=
  (a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • tl2 a

/-- Braid generator σ_3 = a I + a^{-1} U_3 on V_1^{⊗4}. -/
def sig3 {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R :=
  (a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • tl3 a

/-- Inverse braid generator σ_1^{-1} = a^{-1} I + a U_1 on V_1^{⊗4}. -/
def sig1Inv {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R :=
  ((a⁻¹ : Rˣ) : R) • LinearMap.id + (a : R) • tl1 a

/-- Inverse braid generator σ_2^{-1} = a^{-1} I + a U_2 on V_1^{⊗4}. -/
def sig2Inv {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R :=
  ((a⁻¹ : Rˣ) : R) • LinearMap.id + (a : R) • tl2 a

/-- Inverse braid generator σ_3^{-1} = a^{-1} I + a U_3 on V_1^{⊗4}. -/
def sig3Inv {R : Type u} [CommRing R] (a : Rˣ) : T4 R →ₗ[R] T4 R :=
  ((a⁻¹ : Rˣ) : R) • LinearMap.id + (a : R) • tl3 a

theorem main : ∀ (R : Type u) [CommRing R] (a : Rˣ), sig1 a ∘ₗ sig1Inv a = LinearMap.id ∧ sig1Inv a ∘ₗ sig1 a = LinearMap.id ∧ sig2 a ∘ₗ sig2Inv a = LinearMap.id ∧ sig2Inv a ∘ₗ sig2 a = LinearMap.id ∧ sig3 a ∘ₗ sig3Inv a = LinearMap.id ∧ sig3Inv a ∘ₗ sig3 a = LinearMap.id ∧ sig1 a ∘ₗ sig2 a ∘ₗ sig1 a = sig2 a ∘ₗ sig1 a ∘ₗ sig2 a ∧ sig2 a ∘ₗ sig3 a ∘ₗ sig2 a = sig3 a ∘ₗ sig2 a ∘ₗ sig3 a ∧ sig1 a ∘ₗ sig3 a = sig3 a ∘ₗ sig1 a ∧ (sig1 a - (a : R) • LinearMap.id) ∘ₗ (sig1 a + ((a⁻¹ : Rˣ) : R) ^ 3 • LinearMap.id) = 0 ∧ (sig2 a - (a : R) • LinearMap.id) ∘ₗ (sig2 a + ((a⁻¹ : Rˣ) : R) ^ 3 • LinearMap.id) = 0 ∧ (sig3 a - (a : R) • LinearMap.id) ∘ₗ (sig3 a + ((a⁻¹ : Rˣ) : R) ^ 3 • LinearMap.id) = 0 ∧ e0 a ∈ Inv4 R a ∧ e1 a ∈ Inv4 R a ∧ (IsUnit (1 + (a : R) ^ 4) → ∀ v ∈ Inv4 R a, ∃ c0 c1 : R, v = c0 • e0 a + c1 • e1 a) ∧ (∀ c0 c1 : R, c0 • e0 a + c1 • e1 a = 0 → c0 = 0 ∧ c1 = 0) ∧ sig1 a (e0 a) = -(((a⁻¹ : Rˣ) : R) ^ 3) • e0 a ∧ sig1 a (e1 a) = ((a⁻¹ : Rˣ) : R) • e0 a + (a : R) • e1 a ∧ sig2 a (e0 a) = (a : R) • e0 a + ((a⁻¹ : Rˣ) : R) • e1 a ∧ sig2 a (e1 a) = -(((a⁻¹ : Rˣ) : R) ^ 3) • e1 a ∧ sig3 a (e0 a) = -(((a⁻¹ : Rˣ) : R) ^ 3) • e0 a ∧ sig3 a (e1 a) = ((a⁻¹ : Rˣ) : R) • e0 a + (a : R) • e1 a := by sorry

end OMA.S_mo_95904
