import OMAStatements.S_mo_95904
import Mathlib

open OMA.S_mo_95904

section Helpers

variable {R : Type*} [CommRing R] (a : Rˣ)

private lemma a_val_eq : (a : R) = ((a ^ (1 : ℤ) : Rˣ) : R) := by simp
private lemma ai_val_eq : ((a⁻¹ : Rˣ) : R) = ((a ^ (-1 : ℤ) : Rˣ) : R) := by simp

private lemma a_zpow_mul (m n : ℤ) :
    ((a ^ m : Rˣ) : R) * ((a ^ n : Rˣ) : R) = ((a ^ (m + n) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

private lemma a_zpow_pow (m : ℤ) (n : ℕ) :
    ((a ^ m : Rˣ) : R) ^ n = ((a ^ (m * n) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

private lemma a_zpow_zero : ((a ^ (0 : ℤ) : Rˣ) : R) = 1 := by simp

private lemma a_zpow_mul_mid (m n : ℤ) (x : R) :
    ((a ^ m : Rˣ) : R) * x * ((a ^ n : Rˣ) : R) = ((a ^ (m + n) : Rˣ) : R) * x := by
  rw [mul_right_comm, ← Units.val_mul, ← zpow_add]

private lemma a_zpow_mul_mid_r (m n : ℤ) (x : R) :
    x * ((a ^ m : Rˣ) : R) * ((a ^ n : Rˣ) : R) = x * ((a ^ (m + n) : Rˣ) : R) := by
  rw [mul_assoc, ← Units.val_mul, ← zpow_add]

private lemma a_zpow_mul_mid_l (m n : ℤ) (x : R) :
    ((a ^ m : Rˣ) : R) * (((a ^ n : Rˣ) : R) * x) = ((a ^ (m + n) : Rˣ) : R) * x := by
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add]

private lemma mul_ai : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv

private lemma a_pow_mul_ai_pow (m n : ℕ) :
    (a : R) ^ m * ((a⁻¹ : Rˣ) : R) ^ n = ((a ^ ((m : ℤ) - (n : ℤ)) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, sub_eq_add_neg]

private lemma a_pow_to_zpow (m : ℕ) : (a : R) ^ m = ((a ^ (m : ℤ) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, zpow_natCast]

private lemma ai_pow_to_zpow (n : ℕ) : ((a⁻¹ : Rˣ) : R) ^ n = ((a ^ (-(n : ℤ)) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, zpow_neg]

private lemma tlPair_sq_apply (f : Fin 2 × Fin 2 → R) (p : Fin 2 × Fin 2) :
    tlPair a (tlPair a f) p = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * tlPair a f p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, tlPair, mul_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma tl1_sq : tl1 a ∘ₗ tl1 a = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • tl1 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tlPair_sq_apply a (fun p => v (p.1, p.2, i3, i4)) (i1, i2)

private lemma tl2_sq : tl2 a ∘ₗ tl2 a = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • tl2 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tlPair_sq_apply a (fun p => v (i1, p.1, p.2, i4)) (i2, i3)

private lemma tl3_sq : tl3 a ∘ₗ tl3 a = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • tl3 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tlPair_sq_apply a (fun p => v (i1, i2, p.1, p.2)) (i3, i4)

private lemma tl3_121 (g : Fin 2 × Fin 2 × Fin 2 → R) (x y z : Fin 2) :
    let u1 : (Fin 2 × Fin 2 × Fin 2 → R) → (Fin 2 × Fin 2 × Fin 2 → R) :=
      fun h t => tlPair a (fun p => h (p.1, p.2, t.2.2)) (t.1, t.2.1)
    let u2 : (Fin 2 × Fin 2 × Fin 2 → R) → (Fin 2 × Fin 2 × Fin 2 → R) :=
      fun h t => tlPair a (fun p => h (t.1, p.1, p.2)) (t.2.1, t.2.2)
    u1 (u2 (u1 g)) (x, y, z) = u1 g (x, y, z) := by
  intro u1 u2
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, u1, u2, tlPair, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma tl3_212 (g : Fin 2 × Fin 2 × Fin 2 → R) (x y z : Fin 2) :
    let u1 : (Fin 2 × Fin 2 × Fin 2 → R) → (Fin 2 × Fin 2 × Fin 2 → R) :=
      fun h t => tlPair a (fun p => h (p.1, p.2, t.2.2)) (t.1, t.2.1)
    let u2 : (Fin 2 × Fin 2 × Fin 2 → R) → (Fin 2 × Fin 2 × Fin 2 → R) :=
      fun h t => tlPair a (fun p => h (t.1, p.1, p.2)) (t.2.1, t.2.2)
    u2 (u1 (u2 g)) (x, y, z) = u2 g (x, y, z) := by
  intro u1 u2
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, u1, u2, tlPair, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma tl1_tl2_tl1 : tl1 a ∘ₗ tl2 a ∘ₗ tl1 a = tl1 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tl3_121 a (fun t => v (t.1, t.2.1, t.2.2, i4)) i1 i2 i3

private lemma tl2_tl1_tl2 : tl2 a ∘ₗ tl1 a ∘ₗ tl2 a = tl2 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tl3_212 a (fun t => v (t.1, t.2.1, t.2.2, i4)) i1 i2 i3

private lemma tl2_tl3_tl2 : tl2 a ∘ₗ tl3 a ∘ₗ tl2 a = tl2 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tl3_121 a (fun t => v (i1, t.1, t.2.1, t.2.2)) i2 i3 i4

private lemma tl3_tl2_tl3 : tl3 a ∘ₗ tl2 a ∘ₗ tl3 a = tl3 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  exact tl3_212 a (fun t => v (i1, t.1, t.2.1, t.2.2)) i2 i3 i4

private lemma tl1_tl3 : tl1 a ∘ₗ tl3 a = tl3 a ∘ₗ tl1 a := by
  apply LinearMap.ext; intro v; funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, LinearMap.comp_apply, tl1, tl3,
      LinearMap.coe_mk, AddHom.coe_mk, tlPair] <;> ring

private lemma tl_mul_inv (T : T4 R →ₗ[R] T4 R)
    (hsq : T ∘ₗ T = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • T) :
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) ∘ₗ
    (((a⁻¹ : Rˣ) : R) • LinearMap.id + (a : R) • T) = LinearMap.id := by
  apply LinearMap.ext; intro v; funext i
  have hT : T (T v) i = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * T v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hsq) i
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT]
  linear_combination (v i - ((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * T v i) * mul_ai a

private lemma tl_inv_mul (T : T4 R →ₗ[R] T4 R)
    (hsq : T ∘ₗ T = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • T) :
    (((a⁻¹ : Rˣ) : R) • LinearMap.id + (a : R) • T) ∘ₗ
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) = LinearMap.id := by
  apply LinearMap.ext; intro v; funext i
  have hT : T (T v) i = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * T v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hsq) i
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT]
  linear_combination (v i - ((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * T v i) * mul_ai a

private lemma tl_hecke (T : T4 R →ₗ[R] T4 R)
    (hsq : T ∘ₗ T = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • T) :
    (((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) - (a : R) • LinearMap.id) ∘ₗ
    (((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) + ((a⁻¹ : Rˣ) : R) ^ 3 • LinearMap.id) = 0 := by
  apply LinearMap.ext; intro v; funext i
  have hT : T (T v) i = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * T v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hsq) i
  have h22 : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [a_pow_mul_ai_pow]; simp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply, map_add, map_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hT]
  linear_combination T v i * (mul_ai a - h22)

private lemma braid_of_tl (T S : T4 R →ₗ[R] T4 R)
    (hT : T ∘ₗ T = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • T)
    (hS : S ∘ₗ S = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) • S)
    (hTST : T ∘ₗ S ∘ₗ T = T)
    (hSTS : S ∘ₗ T ∘ₗ S = S) :
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) ∘ₗ
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • S) ∘ₗ
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) =
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • S) ∘ₗ
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • T) ∘ₗ
    ((a : R) • LinearMap.id + ((a⁻¹ : Rˣ) : R) • S) := by
  apply LinearMap.ext; intro v; funext i
  have hTv : T (T v) i = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * T v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hT) i
  have hSv : S (S v) i = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) * S v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hS) i
  have hTSTv : T (S (T v)) i = T v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hTST) i
  have hSTSv : S (T (S v)) i = S v i :=
    congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) hSTS) i
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hTv, hSv, hTSTv, hSTSv]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a, a_zpow_mul_mid_l a]
  (try norm_num)
  (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a, a_zpow_mul_mid_l a])
  (try norm_num)
  (try simp only [zpow_zero, zpow_one, Units.val_one])
  ring

private lemma e0_mem_inv4 : e0 a ∈ Inv4 R a := by
  refine ⟨funext fun ⟨i1, i2, i3, i4⟩ => ?_, funext fun ⟨i1, i2, i3, i4⟩ => ?_, funext fun ⟨i1, i2, i3, i4⟩ => ?_⟩
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, actK, kEig, e0, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, mul_one] <;>
      ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, actE, kEig, e0, Pi.zero_apply, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add] <;>
      ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, actF, kInvEig, e0, Pi.zero_apply, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add] <;>
      ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma e1_mem_inv4 : e1 a ∈ Inv4 R a := by
  refine ⟨funext fun ⟨i1, i2, i3, i4⟩ => ?_, funext fun ⟨i1, i2, i3, i4⟩ => ?_, funext fun ⟨i1, i2, i3, i4⟩ => ?_⟩
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, actK, kEig, e1, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, mul_one] <;>
      ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, actE, kEig, e1, Pi.zero_apply, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add] <;>
      ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, actF, kInvEig, e1, Pi.zero_apply, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add] <;>
      ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma eq_zero_of_a_pow_mul {m : ℕ} {x : R} (h : (a : R) ^ m * x = 0) : x = 0 := by
  have hh := congr_arg (fun t => ((a⁻¹ : Rˣ) : R) ^ m * t) h
  simp only [mul_zero, ← mul_assoc] at hh
  have hm : ((a⁻¹ : Rˣ) : R) ^ m * (a : R) ^ m = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  rwa [hm, one_mul] at hh

private lemma inv4_span (hunit : IsUnit (1 + (a : R) ^ 4)) (v : T4 R) (hv : v ∈ Inv4 R a) :
    ∃ c0 c1 : R, v = c0 • e0 a + c1 • e1 a := by
  have h22 : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [a_pow_mul_ai_pow]; simp
  have hkill_u : ∀ x : R, (1 + (a : R) ^ 4) * x = 0 → x = 0 := by
    rcases hunit with ⟨u, hu⟩
    intro x hx
    rw [← hu] at hx
    have := congr_arg (fun t => ((u⁻¹ : Rˣ) : R) * t) hx
    simpa [← mul_assoc] using this
  let c1 : R := v (0, 0, 1, 1)
  let c0 : R := v (0, 1, 0, 1) + ((a⁻¹ : Rˣ) : R) ^ 2 * c1
  refine ⟨c0, c1, ?_⟩
  let w : T4 R := v - (c0 • e0 a + c1 • e1 a)
  suffices hw0 : w = 0 by exact sub_eq_zero.mp hw0
  have hw_mem : w ∈ Inv4 R a :=
    (Inv4 R a).sub_mem hv ((Inv4 R a).add_mem ((Inv4 R a).smul_mem c0 (e0_mem_inv4 a))
      ((Inv4 R a).smul_mem c1 (e1_mem_inv4 a)))
  have hE : ∀ i : Idx4, actE a w i = 0 := fun i => congr_fun hw_mem.2.1 i
  have hF : ∀ i : Idx4, actF a w i = 0 := fun i => congr_fun hw_mem.2.2 i
  have w0011 : w (0, 0, 1, 1) = 0 := by simp [w, c1, e0, e1]
  have w0101 : w (0, 1, 0, 1) = 0 := by simp [w, c0, c1, e0, e1]; ring
  have w1001 : w (1, 0, 0, 1) = 0 := by
    have h := hE (0, 0, 0, 1)
    simp only [actE, kEig, w0011, w0101] at h; norm_num at h
    apply eq_zero_of_a_pow_mul a (m := 2)
    have hh := congr_arg (fun t => t) h
    ring_nf at hh
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [zpow_zero, zpow_one, Units.val_one] at hh)
    rw [a_pow_to_zpow a 2]; exact hh
  have w1010 : w (1, 0, 1, 0) = 0 := by
    have h := hF (1, 0, 1, 1)
    simp only [actF, kInvEig, w0011, w1001] at h; norm_num at h
    apply eq_zero_of_a_pow_mul a (m := 2)
    ring_nf at h
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at h)
    (try norm_num at h)
    (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at h)
    (try norm_num at h)
    rw [a_pow_to_zpow a 2]; exact h
  have w0110 : w (0, 1, 1, 0) = 0 := by
    have h := hE (0, 0, 1, 0)
    simp only [actE, kEig, w0011, w1010] at h; norm_num at h
    simpa [mul_comm, h22] using h
  have w1100 : w (1, 1, 0, 0) = 0 := by
    have h := hE (0, 1, 0, 0)
    simp only [actE, kEig, w0101, w0110] at h; norm_num at h
    apply eq_zero_of_a_pow_mul a (m := 2)
    ring_nf at h
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at h)
    (try norm_num at h)
    (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at h)
    (try norm_num at h)
    rw [a_pow_to_zpow a 2]; exact h
  have w0000 : w (0, 0, 0, 0) = 0 := by
    have h := hF (1, 0, 0, 0)
    simp only [actF, kInvEig] at h; norm_num at h
    exact h
  have w1111 : w (1, 1, 1, 1) = 0 := by
    have h := hE (0, 1, 1, 1)
    simp only [actE, kEig] at h; norm_num at h
    have hh := congr_arg (fun t => (a : R) ^ 6 * t) h
    simp only [mul_zero] at hh
    have h66 : (a : R) ^ 6 * ((a⁻¹ : Rˣ) : R) ^ 6 = 1 := by rw [a_pow_mul_ai_pow]; simp
    linear_combination hh - w (1, 1, 1, 1) * h66
  have w0100_eq : w (0, 1, 0, 0) = -((a : R) ^ 2) * w (1, 0, 0, 0) := by
    have h := hF (1, 1, 0, 0)
    simp only [actF, kInvEig] at h; norm_num at h
    linear_combination h
  have w0010_eq : w (0, 0, 1, 0) = -w (1, 0, 0, 0) := by
    have h := hF (1, 0, 1, 0)
    simp only [actF, kInvEig] at h; norm_num at h
    linear_combination h - w (1, 0, 0, 0) * h22
  have w1000 : w (1, 0, 0, 0) = 0 := by
    have h := hF (0, 1, 1, 0)
    simp only [actF, kInvEig] at h; norm_num at h
    rw [w0010_eq, w0100_eq] at h
    apply hkill_u
    have hh := congr_arg (fun t => -((a : R) ^ 2) * t) h
    simp only [mul_zero] at hh
    ring_nf at hh
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [zpow_zero, zpow_one, Units.val_one] at hh)
    linear_combination hh
  have w0100 : w (0, 1, 0, 0) = 0 := by rw [w0100_eq, w1000, mul_zero]
  have w0010 : w (0, 0, 1, 0) = 0 := by rw [w0010_eq, w1000, neg_zero]
  have w0001 : w (0, 0, 0, 1) = 0 := by
    have h := hF (1, 0, 0, 1)
    simp only [actF, kInvEig, w1000] at h; norm_num at h
    exact h
  have w1011_eq : w (1, 0, 1, 1) = -(((a⁻¹ : Rˣ) : R) ^ 2) * w (0, 1, 1, 1) := by
    have h := hE (0, 0, 1, 1)
    simp only [actE, kEig] at h; norm_num at h
    have hh := congr_arg (fun t => (a : R) ^ 2 * t) h
    simp only [mul_zero] at hh
    ring_nf at hh
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [zpow_zero, zpow_one, Units.val_one] at hh)
    linear_combination hh
  have w1101_eq : w (1, 1, 0, 1) = -w (0, 1, 1, 1) := by
    have h := hE (0, 1, 0, 1)
    simp only [actE, kEig] at h; norm_num at h
    have hh := congr_arg (fun t => (a : R) ^ 2 * t) h
    simp only [mul_zero, mul_add] at hh
    simp only [← mul_assoc, h22, one_mul] at hh
    linear_combination hh
  have w0111 : w (0, 1, 1, 1) = 0 := by
    have h := hE (1, 0, 0, 1)
    simp only [actE, kEig] at h; norm_num at h
    rw [w1011_eq, w1101_eq] at h
    apply hkill_u
    have hh := congr_arg (fun t => -((a : R) ^ 4) * t) h
    simp only [mul_zero] at hh
    ring_nf at hh
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [zpow_zero, zpow_one, Units.val_one] at hh)
    linear_combination hh
  have w1011 : w (1, 0, 1, 1) = 0 := by rw [w1011_eq, w0111, mul_zero]
  have w1101 : w (1, 1, 0, 1) = 0 := by rw [w1101_eq, w0111, neg_zero]
  have w1110 : w (1, 1, 1, 0) = 0 := by
    have h := hE (0, 1, 1, 0)
    simp only [actE, kEig, w0111] at h; norm_num at h
    have hh := congr_arg (fun t => (a : R) ^ 2 * t) h
    simp only [mul_zero] at hh
    ring_nf at hh
    (try simp only [a_val_eq a, ai_val_eq a, a_zpow_pow a, a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [a_zpow_mul_mid a, a_zpow_mul a, a_zpow_mul_mid_r a] at hh)
    (try norm_num at hh)
    (try simp only [zpow_zero, zpow_one, Units.val_one] at hh)
    exact hh
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4
  · exact w0000
  · exact w0001
  · exact w0010
  · exact w0011
  · exact w0100
  · exact w0101
  · exact w0110
  · exact w0111
  · exact w1000
  · exact w1001
  · exact w1010
  · exact w1011
  · exact w1100
  · exact w1101
  · exact w1110
  · exact w1111

private lemma e0_e1_linind (c0 c1 : R) (h : c0 • e0 a + c1 • e1 a = 0) :
    c0 = 0 ∧ c1 = 0 := by
  have hc1 : c1 = 0 := by
    have := congr_fun h (0, 0, 1, 1)
    simpa [e0, e1] using this
  have hc0 : c0 = 0 := by
    have := congr_fun h (0, 1, 0, 1)
    simpa [e0, e1, hc1] using this
  exact ⟨hc0, hc1⟩

private lemma fk_sig1_e0 : sig1 a (e0 a) = -(((a⁻¹ : Rˣ) : R) ^ 3) • e0 a := by
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sig1, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, tl1, LinearMap.coe_mk, AddHom.coe_mk, tlPair,
      e0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma fk_sig1_e1 : sig1 a (e1 a) = ((a⁻¹ : Rˣ) : R) • e0 a + (a : R) • e1 a := by
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sig1, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, tl1, LinearMap.coe_mk, AddHom.coe_mk, tlPair,
      e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma fk_sig2_e0 : sig2 a (e0 a) = (a : R) • e0 a + ((a⁻¹ : Rˣ) : R) • e1 a := by
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sig2, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, tl2, LinearMap.coe_mk, AddHom.coe_mk, tlPair,
      e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma fk_sig2_e1 : sig2 a (e1 a) = -(((a⁻¹ : Rˣ) : R) ^ 3) • e1 a := by
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sig2, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, tl2, LinearMap.coe_mk, AddHom.coe_mk, tlPair,
      e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma fk_sig3_e0 : sig3 a (e0 a) = -(((a⁻¹ : Rˣ) : R) ^ 3) • e0 a := by
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sig3, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, tl3, LinearMap.coe_mk, AddHom.coe_mk, tlPair,
      e0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

private lemma fk_sig3_e1 : sig3 a (e1 a) = ((a⁻¹ : Rˣ) : R) • e0 a + (a : R) • e1 a := by
  funext ⟨i1, i2, i3, i4⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sig3, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, tl3, LinearMap.coe_mk, AddHom.coe_mk, tlPair,
      e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    ((try simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg]); (try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]); (try ring))

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_95904.main := by
  intro R _ a
  exact ⟨tl_mul_inv a _ (tl1_sq a), tl_inv_mul a _ (tl1_sq a),
         tl_mul_inv a _ (tl2_sq a), tl_inv_mul a _ (tl2_sq a),
         tl_mul_inv a _ (tl3_sq a), tl_inv_mul a _ (tl3_sq a),
         braid_of_tl a _ _ (tl1_sq a) (tl2_sq a) (tl1_tl2_tl1 a) (tl2_tl1_tl2 a),
         braid_of_tl a _ _ (tl2_sq a) (tl3_sq a) (tl2_tl3_tl2 a) (tl3_tl2_tl3 a),
         by
           apply LinearMap.ext; intro v; funext i
           have hc : tl1 a (tl3 a v) i = tl3 a (tl1 a v) i :=
             congr_fun (congr_arg (fun f : T4 R →ₗ[R] T4 R => f v) (tl1_tl3 a)) i
           simp only [sig1, sig3, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
             LinearMap.id_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
           ring,
         tl_hecke a _ (tl1_sq a), tl_hecke a _ (tl2_sq a), tl_hecke a _ (tl3_sq a),
         e0_mem_inv4 a, e1_mem_inv4 a,
         fun hu v hv => inv4_span a hu v hv,
         fun c0 c1 h => e0_e1_linind a c0 c1 h,
         fk_sig1_e0 a, fk_sig1_e1 a, fk_sig2_e0 a, fk_sig2_e1 a, fk_sig3_e0 a, fk_sig3_e1 a⟩
