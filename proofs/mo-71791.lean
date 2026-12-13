import OMAStatements.S_mo_71791
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic

open OMA.S_mo_71791 LaurentPolynomial

namespace OMA.P_mo_71791

noncomputable section

theorem coeff_add_apply {R : Type*} [CommRing R] (f g : LaurentPolynomial R) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  simp

theorem coeff_sub_apply {R : Type*} [CommRing R] (f g : LaurentPolynomial R) (k : ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := by
  simp

theorem coeff_neg_apply {R : Type*} [CommRing R] (f : LaurentPolynomial R) (k : ℤ) :
    (-f).coeff k = -(f.coeff k) := by
  simp

theorem coeff_zero_apply {R : Type*} [CommRing R] (k : ℤ) :
    (0 : LaurentPolynomial R).coeff k = 0 := by
  simp

theorem coeff_C_mul {R : Type*} [CommRing R] (r : R) (f : LaurentPolynomial R) (k : ℤ) :
    (C r * f).coeff k = r * f.coeff k := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  simp

theorem coeff_T_mul {R : Type*} [CommRing R] (n : ℤ) (f : LaurentPolynomial R) (k : ℤ) :
    (T n * f).coeff k = f.coeff (k - n) := by
  have hmain : ∀ g : ℤ →₀ R, (T n * AddMonoidAlgebra.ofCoeff g).coeff k = g (k - n) := by
    intro g
    refine Finsupp.induction g ?_ ?_
    · change (T n * (0 : LaurentPolynomial R)).coeff k = 0
      simp
    · intro m a g' _ _ ih
      have hof : AddMonoidAlgebra.ofCoeff (Finsupp.single m a + g') =
          AddMonoidAlgebra.single m a + AddMonoidAlgebra.ofCoeff g' :=
        AddMonoidAlgebra.coeffAddEquiv.symm.map_add (Finsupp.single m a) g'
      rw [hof, mul_add, coeff_add_apply, ih, Finsupp.add_apply]
      congr 1
      change (AddMonoidAlgebra.single n (1 : R) * AddMonoidAlgebra.single m a).coeff k =
        Finsupp.single m a (k - n)
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      change Finsupp.single (n + m) a k = Finsupp.single m a (k - n)
      simp only [Finsupp.single_apply]
      congr 1
      exact propext ⟨fun hm => by omega, fun hm => by omega⟩
  exact hmain f.coeff

theorem coeff_C_mul_T {R : Type*} [CommRing R] (r : R) (n k : ℤ) :
    (C r * T n).coeff k = if n = k then r else 0 := by
  rw [coeff_C_mul, T_apply]
  split_ifs <;> simp

def posPart {R : Type*} [CommRing R] (f : LaurentPolynomial R) : posSubmodule R :=
  ⟨AddMonoidAlgebra.ofCoeff (f.coeff.filter fun n : ℤ => 0 ≤ n), fun n hn => by
    change (f.coeff.filter fun m : ℤ => 0 ≤ m) n = 0
    rw [Finsupp.filter_apply_neg _ _ (not_le.mpr hn)]⟩

theorem coeff_posPart {R : Type*} [CommRing R] (f : LaurentPolynomial R) (k : ℤ) :
    (posPart f).1.coeff k = if 0 ≤ k then f.coeff k else 0 := by
  change (f.coeff.filter fun m : ℤ => 0 ≤ m) k = if 0 ≤ k then f.coeff k else 0
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, Finsupp.filter_apply_pos _ _ hk]
  · rw [if_neg hk, Finsupp.filter_apply_neg _ _ hk]

def strictNegPart {R : Type*} [CommRing R] (f : LaurentPolynomial R) : negSubmodule R :=
  ⟨f - (posPart f).1, fun n hn => by
    rw [coeff_sub_apply, coeff_posPart, if_pos (le_of_lt hn), sub_self]⟩

theorem coeff_strictNegPart {R : Type*} [CommRing R] (f : LaurentPolynomial R) (k : ℤ) :
    (strictNegPart f).1.coeff k = if k < 0 then f.coeff k else 0 := by
  change (f - (posPart f).1).coeff k = if k < 0 then f.coeff k else 0
  rw [coeff_sub_apply, coeff_posPart]
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_neg (not_lt.mpr hk), sub_self]
  · rw [if_neg hk, if_pos (lt_of_not_ge hk), sub_zero]

/-- Jason Starr's rank-2 vector bundle transition matrix on `ℙ¹_R`:
`[[1, -t*T], [0, -T^2]] ∈ GL_2(R[T, T⁻¹])`. -/
def starrTransition {R : Type*} [CommRing R] (t : R) :
    Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial R) where
  val := !![1, -(C t * T 1); 0, -(T 2)]
  inv := !![1, -(C t * T (-1)); 0, -(T (-2))]
  val_inv := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, one_mul, zero_mul, mul_zero,
        add_zero, neg_mul, mul_neg, neg_neg]
    · change -(C t * T (-1)) + C t * T 1 * T (-2) = 0
      calc -(C t * T (-1)) + C t * T 1 * T (-2)
          = -(C t * T (-1)) + C t * (T 1 * T (-2)) := by ring
        _ = -(C t * T (-1)) + C t * T (1 + -2) := by rw [← T_add]
        _ = -(C t * T (-1)) + C t * T (-1) := by norm_num
        _ = 0 := by ring
    · change (0 : LaurentPolynomial R) = 0
      rfl
    · rw [neg_zero, zero_add, ← T_add]
      norm_num
  inv_val := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, one_mul, zero_mul, mul_zero,
        add_zero, neg_mul, mul_neg, neg_neg]
    · change -(C t * T 1) + C t * T (-1) * T 2 = 0
      calc -(C t * T 1) + C t * T (-1) * T 2
          = -(C t * T 1) + C t * (T (-1) * T 2) := by ring
        _ = -(C t * T 1) + C t * T (-1 + 2) := by rw [← T_add]
        _ = -(C t * T 1) + C t * T 1 := by norm_num
        _ = 0 := by ring
    · change (0 : LaurentPolynomial R) = 0
      rfl
    · rw [neg_zero, zero_add, ← T_add]
      norm_num

theorem cechMap_starr_apply {R : Type*} [CommRing R] (t : R)
    (v : (Fin 2 → posSubmodule R) × (Fin 2 → negSubmodule R)) :
    cechMap R (starrTransition t) v 0 =
        (v.1 0).1 - (v.2 0).1 + C t * T 1 * (v.2 1).1 ∧
      cechMap R (starrTransition t) v 1 =
        (v.1 1).1 + T 2 * (v.2 1).1 := by
  constructor
  · simp only [cechMap, starrTransition, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  · simp only [cechMap, starrTransition, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring

theorem cechMap_starr_surjective {R : Type*} [CommRing R] (t : R) :
    Function.Surjective (cechMap R (starrTransition t)) := by
  intro u
  let q₂ : negSubmodule R := strictNegPart (T (-2) * u 1)
  have hp₂_mem : u 1 - T 2 * q₂.1 ∈ posSubmodule R := by
    intro n hn
    change (u 1 - T 2 * (strictNegPart (T (-2) * u 1)).1).coeff n = 0
    rw [coeff_sub_apply, coeff_T_mul, coeff_strictNegPart]
    have hlt : n - 2 < 0 := by omega
    rw [if_pos hlt, coeff_T_mul]
    have hsub : n - 2 - -2 = n := by omega
    rw [hsub, sub_self]
  let p₂ : posSubmodule R := ⟨u 1 - T 2 * q₂.1, hp₂_mem⟩
  let w : LaurentPolynomial R := u 0 - C t * T 1 * q₂.1
  let p₁ : posSubmodule R := posPart w
  let q₁ : negSubmodule R := -strictNegPart w
  refine ⟨(![p₁, p₂], ![q₁, q₂]), ?_⟩
  funext i
  fin_cases i
  · change cechMap R (starrTransition t) (![p₁, p₂], ![q₁, q₂]) 0 = u 0
    rw [(cechMap_starr_apply t _).1]
    change (posPart w).1 - (-(strictNegPart w).1) + C t * T 1 * q₂.1 = u 0
    simp only [strictNegPart, w]
    ring
  · change cechMap R (starrTransition t) (![p₁, p₂], ![q₁, q₂]) 1 = u 1
    rw [(cechMap_starr_apply t _).2]
    change (u 1 - T 2 * q₂.1) + T 2 * q₂.1 = u 1
    ring

theorem free_H1_starr {R : Type*} [CommRing R] (t : R) :
    Module.Free R (H1 R (starrTransition t)) := by
  have htop : LinearMap.range (cechMap R (starrTransition t)) = ⊤ :=
    LinearMap.range_eq_top.mpr (cechMap_starr_surjective t)
  have : Subsingleton (H1 R (starrTransition t)) := by
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn' a fun x => Quotient.inductionOn' b fun y => ?_
    exact (Submodule.Quotient.eq _).mpr (by rw [htop]; trivial)
  exact Module.Free.of_subsingleton R (H1 R (starrTransition t))

def h0ToFun {R : Type*} [CommRing R] (t : R) (c : Fin 4 → R) :
    H0 R (starrTransition t) := by
  let p₁ : posSubmodule R :=
    ⟨-(C (t * c 0) * T 1) + C (c 3), fun n hn => by
      rw [coeff_add_apply, coeff_neg_apply, coeff_C_mul_T, C_apply,
        if_neg (by omega), if_neg (by omega)]
      simp⟩
  let p₂ : posSubmodule R :=
    ⟨-(C (c 0) * T 2 + C (c 1) * T 1 + C (c 2)), fun n hn => by
      rw [coeff_neg_apply, coeff_add_apply, coeff_add_apply, coeff_C_mul_T, coeff_C_mul_T, C_apply,
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp⟩
  let q₁ : negSubmodule R :=
    ⟨C (c 3 + t * c 1) + C (t * c 2) * T (-1), fun n hn => by
      rw [coeff_add_apply, coeff_C_mul_T, C_apply, if_neg (by omega), if_neg (by omega)]
      simp⟩
  let q₂ : negSubmodule R :=
    ⟨C (c 0) + C (c 1) * T (-1) + C (c 2) * T (-2), fun n hn => by
      rw [coeff_add_apply, coeff_add_apply, coeff_C_mul_T, coeff_C_mul_T, C_apply,
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp⟩
  refine ⟨(![p₁, p₂], ![q₁, q₂]), ?_⟩
  rw [LinearMap.mem_ker]
  funext i
  fin_cases i
  · change cechMap R (starrTransition t) (![p₁, p₂], ![q₁, q₂]) 0 = 0
    rw [(cechMap_starr_apply t _).1]
    change (-(C (t * c 0) * T 1) + C (c 3)) - (C (c 3 + t * c 1) + C (t * c 2) * T (-1)) +
        C t * T 1 * (C (c 0) + C (c 1) * T (-1) + C (c 2) * T (-2)) = 0
    have h1 : C t * T 1 * C (c 0) = C (t * c 0) * T 1 := by
      rw [map_mul]; ring
    have h2 : C t * T 1 * (C (c 1) * T (-1)) = C (t * c 1) := by
      calc C t * T 1 * (C (c 1) * T (-1))
          = C t * C (c 1) * (T 1 * T (-1)) := by ring
        _ = C (t * c 1) * T (1 + -1) := by rw [← map_mul, ← T_add]
        _ = C (t * c 1) := by simp
    have h3 : C t * T 1 * (C (c 2) * T (-2)) = C (t * c 2) * T (-1) := by
      calc C t * T 1 * (C (c 2) * T (-2))
          = C t * C (c 2) * (T 1 * T (-2)) := by ring
        _ = C (t * c 2) * T (1 + -2) := by rw [← map_mul, ← T_add]
        _ = C (t * c 2) * T (-1) := by norm_num
    rw [mul_add, mul_add, h1, h2, h3, map_add]
    ring
  · change cechMap R (starrTransition t) (![p₁, p₂], ![q₁, q₂]) 1 = 0
    rw [(cechMap_starr_apply t _).2]
    change -(C (c 0) * T 2 + C (c 1) * T 1 + C (c 2)) +
        T 2 * (C (c 0) + C (c 1) * T (-1) + C (c 2) * T (-2)) = 0
    have h1 : T 2 * C (c 0) = C (c 0) * T 2 := by ring
    have h2 : T 2 * (C (c 1) * T (-1)) = C (c 1) * T 1 := by
      calc T 2 * (C (c 1) * T (-1)) = C (c 1) * (T 2 * T (-1)) := by ring
        _ = C (c 1) * T (2 + -1) := by rw [← T_add]
        _ = C (c 1) * T 1 := by norm_num
    have h3 : T 2 * (C (c 2) * T (-2)) = C (c 2) := by
      calc T 2 * (C (c 2) * T (-2)) = C (c 2) * (T 2 * T (-2)) := by ring
        _ = C (c 2) * T (2 + -2) := by rw [← T_add]
        _ = C (c 2) := by simp
    rw [mul_add, mul_add, h1, h2, h3]
    ring

def h0Equiv {R : Type*} [CommRing R] (t : R) :
    (Fin 4 → R) ≃ₗ[R] H0 R (starrTransition t) where
  toFun := h0ToFun t
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext <;> (funext i; apply Subtype.ext; fin_cases i <;>
      simp [h0ToFun, map_add, mul_add, add_mul] <;> ring)
  map_smul' r a := by
    apply Subtype.ext
    apply Prod.ext <;> (funext i; apply Subtype.ext; fin_cases i <;>
      simp [h0ToFun, LaurentPolynomial.smul_eq_C_mul, map_mul, map_add] <;> ring)
  invFun v := ![(v.1.2 1).1.coeff 0, (v.1.2 1).1.coeff (-1), (v.1.2 1).1.coeff (-2),
    (v.1.1 0).1.coeff 0]
  left_inv c := by
    funext i
    fin_cases i <;>
      simp [h0ToFun, -map_mul, coeff_C_mul_T, C_apply]
  right_inv v := by
    have hv := LinearMap.mem_ker.mp v.2
    have h0 : (v.1.1 0).1 - (v.1.2 0).1 + C t * T 1 * (v.1.2 1).1 = 0 := by
      have := congr_fun hv 0
      rwa [(cechMap_starr_apply t v.1).1] at this
    have h1 : (v.1.1 1).1 + T 2 * (v.1.2 1).1 = 0 := by
      have := congr_fun hv 1
      rwa [(cechMap_starr_apply t v.1).2] at this
    have hq2_eq : ∀ k : ℤ,
        (v.1.2 1).1.coeff k =
          if k = 0 then (v.1.2 1).1.coeff 0
          else if k = -1 then (v.1.2 1).1.coeff (-1)
          else if k = -2 then (v.1.2 1).1.coeff (-2)
          else 0 := by
      intro k
      by_cases hk0 : k = 0
      · simp [hk0]
      by_cases hk1 : k = -1
      · simp [hk1]
      by_cases hk2 : k = -2
      · simp [hk2]
      rw [if_neg hk0, if_neg hk1, if_neg hk2]
      by_cases hpos : 0 < k
      · exact (v.1.2 1).2 k hpos
      · have hlt : k + 2 < 0 := by omega
        have hc := congr_arg (fun f : LaurentPolynomial R => f.coeff (k + 2)) h1
        rw [coeff_add_apply, coeff_T_mul, coeff_zero_apply,
          (v.1.1 1).2 (k + 2) hlt, zero_add] at hc
        have hsub : k + 2 - 2 = k := by omega
        rwa [hsub] at hc
    have hq2 : (v.1.2 1).1 =
        C ((v.1.2 1).1.coeff 0) + C ((v.1.2 1).1.coeff (-1)) * T (-1) +
        C ((v.1.2 1).1.coeff (-2)) * T (-2) := by
      ext k
      rw [hq2_eq k, coeff_add_apply, coeff_add_apply, coeff_C_mul_T, coeff_C_mul_T, C_apply]
      split_ifs <;> try omega
      all_goals ring
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Subtype.ext
      fin_cases i
      · change -(C (t * (v.1.2 1).1.coeff 0) * T 1) + C ((v.1.1 0).1.coeff 0) = (v.1.1 0).1
        ext k
        rw [coeff_add_apply, coeff_neg_apply, coeff_C_mul_T, C_apply]
        by_cases hkneg : k < 0
        · rw [if_neg (by omega), if_neg (by omega), (v.1.1 0).2 k hkneg]; simp
        · by_cases hk0 : k = 0
          · subst hk0; simp
          · have hkpos : 0 < k := by omega
            have hc := congr_arg (fun f : LaurentPolynomial R => f.coeff k) h0
            rw [coeff_add_apply, coeff_sub_apply, coeff_zero_apply, mul_assoc, coeff_C_mul,
              coeff_T_mul, (v.1.2 0).2 k hkpos, sub_zero, hq2_eq (k - 1)] at hc
            by_cases hk1 : k = 1
            · subst hk1
              simp only [sub_self, ↓reduceIte, one_ne_zero, add_zero] at hc ⊢
              exact (eq_neg_of_add_eq_zero_left hc).symm
            · have hne0 : k - 1 ≠ 0 := by omega
              have hne1 : k - 1 ≠ -1 := by omega
              have hne2 : k - 1 ≠ -2 := by omega
              simp only [hne0, hne1, hne2, ↓reduceIte, mul_zero, add_zero] at hc
              rw [if_neg (by omega), if_neg hk0, hc]; simp
      · change -(C ((v.1.2 1).1.coeff 0) * T 2 + C ((v.1.2 1).1.coeff (-1)) * T 1 +
            C ((v.1.2 1).1.coeff (-2))) = (v.1.1 1).1
        have hp2 : (v.1.1 1).1 = -(T 2 * (v.1.2 1).1) := eq_neg_of_add_eq_zero_left h1
        set c0 := (v.1.2 1).1.coeff 0
        set c1 := (v.1.2 1).1.coeff (-1)
        set c2 := (v.1.2 1).1.coeff (-2)
        rw [hp2, hq2]
        have ha : T 2 * C c0 = C c0 * T 2 := by ring
        have hb : T 2 * (C c1 * T (-1)) = C c1 * T 1 := by
          calc T 2 * (C c1 * T (-1))
              = C c1 * (T 2 * T (-1)) := by ring
            _ = C c1 * T (2 + -1) := by rw [← T_add]
            _ = C c1 * T 1 := by norm_num
        have hc : T 2 * (C c2 * T (-2)) = C c2 := by
          calc T 2 * (C c2 * T (-2))
              = C c2 * (T 2 * T (-2)) := by ring
            _ = C c2 * T (2 + -2) := by rw [← T_add]
            _ = C c2 := by simp
        rw [mul_add, mul_add, ha, hb, hc]
    · funext i
      apply Subtype.ext
      fin_cases i
      · change C ((v.1.1 0).1.coeff 0 + t * (v.1.2 1).1.coeff (-1)) +
            C (t * (v.1.2 1).1.coeff (-2)) * T (-1) = (v.1.2 0).1
        ext k
        rw [coeff_add_apply, coeff_C_mul_T, C_apply]
        by_cases hkpos : 0 < k
        · rw [if_neg (by omega), if_neg (by omega), (v.1.2 0).2 k hkpos]; simp
        · have hc := congr_arg (fun f : LaurentPolynomial R => f.coeff k) h0
          rw [coeff_add_apply, coeff_sub_apply, coeff_zero_apply, mul_assoc, coeff_C_mul,
            coeff_T_mul] at hc
          by_cases hk0 : k = 0
          · subst hk0
            rw [if_pos rfl, if_neg (by omega), add_zero]
            have : (v.1.2 0).1.coeff 0 = (v.1.1 0).1.coeff 0 + t * (v.1.2 1).1.coeff (-1) := by
              have hsub : (0 : ℤ) - 1 = -1 := by omega
              rw [hsub] at hc
              linear_combination -hc
            exact this.symm
          · have hkneg : k < 0 := by omega
            rw [(v.1.1 0).2 k hkneg, zero_sub, hq2_eq (k - 1)] at hc
            by_cases hk1 : k = -1
            · subst hk1
              rw [if_neg (by omega), if_pos rfl, zero_add]
              have heq2 : (-1 : ℤ) - 1 = -2 := by omega
              rw [heq2] at hc
              norm_num at hc
              have : (v.1.2 0).1.coeff (-1) = t * (v.1.2 1).1.coeff (-2) := by
                linear_combination -hc
              exact this.symm
            · have hne0 : k - 1 ≠ 0 := by omega
              have hne1 : k - 1 ≠ -1 := by omega
              have hne2 : k - 1 ≠ -2 := by omega
              simp only [hne0, hne1, hne2, ↓reduceIte, mul_zero, add_zero, neg_eq_zero] at hc
              rw [if_neg hk0, if_neg (by omega), hc]; simp
      · exact hq2.symm

theorem free_H0_starr {R : Type*} [CommRing R] (t : R) :
    Module.Free R (H0 R (starrTransition t)) :=
  Module.Free.of_equiv (h0Equiv t)

theorem cechMap_dual_starr_apply {R : Type*} [CommRing R] (t : R)
    (v : (Fin 2 → posSubmodule R) × (Fin 2 → negSubmodule R)) :
    cechMap R (dualTransition (starrTransition t)) v 0 =
        (v.1 0).1 - (v.2 0).1 ∧
      cechMap R (dualTransition (starrTransition t)) v 1 =
        (v.1 1).1 + C t * T (-1) * (v.2 0).1 + T (-2) * (v.2 1).1 := by
  have hval : (dualTransition (starrTransition t)).val = (starrTransition t).inv.transpose := rfl
  constructor
  · simp only [cechMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    rw [hval]
    simp only [starrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  · simp only [cechMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    rw [hval]
    simp only [starrTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring

theorem not_free_H1_dual_starr {R : Type*} [CommRing R] [IsDomain R] {t : R}
    (ht : Irreducible t) :
    ¬ Module.Free R (H1 R (dualTransition (starrTransition t))) := by
  intro hfree
  have : Module.IsTorsionFree R (H1 R (dualTransition (starrTransition t))) :=
    Module.Free.instIsTorsionFree R (H1 R (dualTransition (starrTransition t)))
  let e : Fin 2 → LaurentPolynomial R := ![0, T (-1)]
  let x : H1 R (dualTransition (starrTransition t)) := Submodule.Quotient.mk e
  have htx : t • x = 0 := by
    change Submodule.Quotient.mk (t • e) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let p0 : posSubmodule R := ⟨1, fun n hn => by
      change (C (1 : R)).coeff n = 0
      rw [C_apply, if_neg (by omega)]⟩
    let q0 : negSubmodule R := ⟨1, fun n hn => by
      change (C (1 : R)).coeff n = 0
      rw [C_apply, if_neg (by omega)]⟩
    refine ⟨(![p0, 0], ![q0, 0]), ?_⟩
    funext i
    fin_cases i
    · change cechMap R (dualTransition (starrTransition t)) (![p0, 0], ![q0, 0]) 0 = (t • e) 0
      rw [(cechMap_dual_starr_apply t _).1]
      simp [p0, q0, e]
    · change cechMap R (dualTransition (starrTransition t)) (![p0, 0], ![q0, 0]) 1 = (t • e) 1
      rw [(cechMap_dual_starr_apply t _).2]
      simp [p0, q0, e, LaurentPolynomial.smul_eq_C_mul]
  have hx0 : x = 0 := (smul_eq_zero.mp htx).resolve_left ht.ne_zero
  have he_mem : e ∈ LinearMap.range (cechMap R (dualTransition (starrTransition t))) :=
    (Submodule.Quotient.mk_eq_zero _).mp hx0
  rcases he_mem with ⟨v, hv⟩
  have h1 : (v.1 1).1 + C t * T (-1) * (v.2 0).1 + T (-2) * (v.2 1).1 = T (-1) := by
    have := congr_fun hv 1
    rw [(cechMap_dual_starr_apply t v).2] at this
    simpa [e] using this
  have hc := congr_arg (fun f : LaurentPolynomial R => f.coeff (-1)) h1
  rw [coeff_add_apply, coeff_add_apply, mul_assoc, coeff_C_mul, coeff_T_mul, coeff_T_mul,
    T_apply, if_pos rfl] at hc
  have h_p1 : (v.1 1).1.coeff (-1) = 0 := (v.1 1).2 (-1) (by omega)
  have h_q1 : (v.2 1).1.coeff (-1 - -2) = 0 := (v.2 1).2 (-1 - -2) (by omega)
  rw [h_p1, h_q1, zero_add, add_zero] at hc
  have hsub : (-1 : ℤ) - -1 = 0 := by omega
  rw [hsub] at hc
  exact ht.not_isUnit (isUnit_iff_exists_inv.mpr ⟨(v.2 0).1.coeff 0, hc⟩)

end

end OMA.P_mo_71791

theorem OMA.solution : type_of% @OMA.S_mo_71791.main := by
  intro R _ _ hDVR
  let _ : IsDiscreteValuationRing R := hDVR
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (R := R)
  exact ⟨2, OMA.P_mo_71791.starrTransition t,
    OMA.P_mo_71791.free_H0_starr t,
    OMA.P_mo_71791.free_H1_starr t,
    OMA.P_mo_71791.not_free_H1_dual_starr ht⟩
