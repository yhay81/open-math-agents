import OMAStatements.S_mo_345844
import Mathlib

open OMA.S_mo_345844

namespace OMA.P_mo_345844

private lemma leftReg_apply {Γ : Type*} [Group Γ] (g : Γ) (f : lp (fun _ : Γ => ℂ) 2) (k : Γ) :
    leftReg Γ g f k = f (g⁻¹ * k) := rfl

private lemma rightReg_apply {Γ : Type*} [Group Γ] (g : Γ) (f : lp (fun _ : Γ => ℂ) 2) (k : Γ) :
    rightReg Γ g f k = f (k * g) := rfl

private lemma conjL2_apply {Γ : Type*} [Group Γ] (f : lp (fun _ : Γ => ℂ) 2) (k : Γ) :
    conjL2 Γ f k = star (f k) := rfl

private lemma leftReg_single {Γ : Type*} [Group Γ] [DecidableEq Γ] (g h : Γ) (c : ℂ) :
    leftReg Γ g (lp.single (E := fun _ : Γ => ℂ) 2 h c) =
      lp.single (E := fun _ : Γ => ℂ) 2 (g * h) c := by
  ext k
  rw [leftReg_apply, lp.single_apply, lp.single_apply]
  by_cases heq : g⁻¹ * k = h
  · have hk : k = g * h := by rw [← heq]; group
    rw [heq, hk, Pi.single_eq_same, Pi.single_eq_same]
  · have hk : k ≠ g * h := fun h' => heq (by rw [h']; group)
    rw [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hk]

private lemma rightReg_single {Γ : Type*} [Group Γ] [DecidableEq Γ] (g h : Γ) (c : ℂ) :
    rightReg Γ g (lp.single (E := fun _ : Γ => ℂ) 2 h c) =
      lp.single (E := fun _ : Γ => ℂ) 2 (h * g⁻¹) c := by
  ext k
  rw [rightReg_apply, lp.single_apply, lp.single_apply]
  by_cases heq : k * g = h
  · have hk : k = h * g⁻¹ := by rw [← heq]; group
    rw [heq, hk, Pi.single_eq_same, Pi.single_eq_same]
  · have hk : k ≠ h * g⁻¹ := fun h' => heq (by rw [h']; group)
    rw [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hk]

private lemma conjL2_single {Γ : Type*} [Group Γ] [DecidableEq Γ] (h : Γ) (c : ℂ) :
    conjL2 Γ (lp.single (E := fun _ : Γ => ℂ) 2 h c) =
      lp.single (E := fun _ : Γ => ℂ) 2 h (star c) := by
  ext k
  rw [conjL2_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma leftReg_mem_groupVN {Γ : Type*} [Group Γ] (g : Γ) : leftReg Γ g ∈ groupVN Γ := by
  intro h
  ext f k
  simp only [ContinuousLinearMap.comp_apply, leftReg_apply, rightReg_apply, mul_assoc]

private lemma rightReg_adjoint {Γ : Type*} [Group Γ] (g : Γ) :
    (rightReg Γ g).adjoint = rightReg Γ g⁻¹ := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [rightReg_apply]
  have he := (Equiv.mulRight g).tsum_eq (fun k : Γ => inner ℂ (x k) (y (k * g⁻¹)))
  simpa [mul_assoc] using he

private lemma leftReg_adjoint {Γ : Type*} [Group Γ] (g : Γ) :
    (leftReg Γ g).adjoint = leftReg Γ g⁻¹ := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [leftReg_apply, inv_inv]
  have he := (Equiv.mulLeft g⁻¹).tsum_eq (fun k : Γ => inner ℂ (x k) (y (g * k)))
  simpa [mul_assoc] using he

private lemma inner_single_left {Γ : Type*} [Group Γ] [DecidableEq Γ] (h : Γ) (c : ℂ)
    (f : lp (fun _ : Γ => ℂ) 2) :
    inner ℂ (lp.single (E := fun _ : Γ => ℂ) 2 h c) f = star c * f h := by
  rw [lp.inner_eq_tsum, tsum_eq_single h]
  · simp [lp.single_apply, RCLike.inner_apply, mul_comm]
  · intro k hk
    simp [lp.single_apply, hk]

private lemma inner_conjL2 {Γ : Type*} [Group Γ] (x y : lp (fun _ : Γ => ℂ) 2) :
    inner ℂ (conjL2 Γ x) (conjL2 Γ y) = inner ℂ y x := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun k => ?_)
  simp [conjL2_apply, RCLike.inner_apply, mul_comm]

private lemma conjL2_invol {Γ : Type*} [Group Γ] (x : lp (fun _ : Γ => ℂ) 2) :
    conjL2 Γ (conjL2 Γ x) = x := by
  ext k; simp [conjL2_apply]

private lemma eq_of_apply_delta1 {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {T₁ T₂ : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (h₁ : T₁ ∈ groupVN Γ) (h₂ : T₂ ∈ groupVN Γ)
    (h : T₁ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) =
         T₂ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) : T₁ = T₂ := by
  have hdelta : ∀ g : Γ,
      T₁ (lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ)) =
      T₂ (lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ)) := by
    intro g
    have hg : lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ) =
        rightReg Γ g⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) := by
      rw [rightReg_single, inv_inv, one_mul]
    rw [hg]
    have e1 := congrArg (fun S => S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) (h₁ g⁻¹)
    have e2 := congrArg (fun S => S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) (h₂ g⁻¹)
    change T₁ (rightReg Γ g⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)) =
      T₂ (rightReg Γ g⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 1))
    rw [show T₁ (rightReg Γ g⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)) =
          rightReg Γ g⁻¹ (T₁ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)) from e1,
        show T₂ (rightReg Γ g⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)) =
          rightReg Γ g⁻¹ (T₂ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)) from e2, h]
  apply ContinuousLinearMap.ext; intro f
  have hsum : HasSum (fun g : Γ => lp.single (E := fun _ : Γ => ℂ) 2 g (f g)) f :=
    lp.hasSum_single (by norm_num) f
  have hs1 : HasSum (fun g : Γ => T₁ (lp.single (E := fun _ : Γ => ℂ) 2 g (f g))) (T₁ f) :=
    hsum.map T₁ T₁.continuous
  have hs2 : HasSum (fun g : Γ => T₂ (lp.single (E := fun _ : Γ => ℂ) 2 g (f g))) (T₂ f) :=
    hsum.map T₂ T₂.continuous
  have heq : (fun g : Γ => T₁ (lp.single (E := fun _ : Γ => ℂ) 2 g (f g))) =
      (fun g : Γ => T₂ (lp.single (E := fun _ : Γ => ℂ) 2 g (f g))) := by
    funext g
    have : lp.single (E := fun _ : Γ => ℂ) 2 g (f g) =
        f g • lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ) := by
      ext k; simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp
    rw [this, map_smul, map_smul, hdelta g]
  rw [heq] at hs1
  exact hs1.unique hs2

private lemma adjoint_delta1_apply {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2} (hT : T ∈ groupVN Γ) (g : Γ) :
    star (T.adjoint (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g) =
      T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g⁻¹ := by
  have h1 : inner ℂ (T.adjoint (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))
      (lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ)) =
      star (T.adjoint (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g) := by
    rw [← inner_conj_symm, inner_single_left, star_one, one_mul]; rfl
  have h2 : inner ℂ (T.adjoint (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))
      (lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ)) =
      inner ℂ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))
        (T (lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ))) :=
    ContinuousLinearMap.adjoint_inner_left T _ _
  have h3 : T (lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ)) =
      rightReg Γ g⁻¹ (T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) := by
    have hg : lp.single (E := fun _ : Γ => ℂ) 2 g (1 : ℂ) =
        rightReg Γ g⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) := by
      rw [rightReg_single, inv_inv, one_mul]
    rw [hg]
    exact congrArg (fun S => S (lp.single (E := fun _ : Γ => ℂ) 2 1 1)) (hT g⁻¹)
  have h4 : inner ℂ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))
      (rightReg Γ g⁻¹ (T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))) =
      T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g⁻¹ := by
    rw [inner_single_left, star_one, one_mul, rightReg_apply, one_mul]
  rw [← h1, h2, h3, h4]

private lemma vnAnti_inner {Γ : Type*} [Group Γ]
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2)
    (x y : lp (fun _ : Γ => ℂ) 2) :
    inner ℂ x (vnAnti Γ T y) = inner ℂ (conjL2 Γ y) (T (conjL2 Γ x)) := by
  change inner ℂ x (conjL2 Γ (T.adjoint (conjL2 Γ y))) = _
  conv_lhs => arg 2; rw [← conjL2_invol x]
  rw [inner_conjL2, ContinuousLinearMap.adjoint_inner_left]

private lemma vnAnti_adjoint {Γ : Type*} [Group Γ]
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    (vnAnti Γ T).adjoint = vnAnti Γ T.adjoint := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, vnAnti_inner,
      inner_conj_symm, vnAnti_inner, ContinuousLinearMap.adjoint_inner_right]

private lemma vnAnti_invol {Γ : Type*} [Group Γ]
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    vnAnti Γ (vnAnti Γ T) = T := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [vnAnti_inner, vnAnti_inner, conjL2_invol, conjL2_invol]

private lemma vnAnti_mul {Γ : Type*} [Group Γ]
    (T₁ T₂ : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    vnAnti Γ (T₁ * T₂) = vnAnti Γ T₂ * vnAnti Γ T₁ := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [vnAnti_inner]
  change inner ℂ (conjL2 Γ y) (T₁ (T₂ (conjL2 Γ x))) = inner ℂ x (vnAnti Γ T₂ (vnAnti Γ T₁ y))
  rw [vnAnti_inner T₂ x (vnAnti Γ T₁ y)]
  have h1 : conjL2 Γ (vnAnti Γ T₁ y) = T₁.adjoint (conjL2 Γ y) := by
    change conjL2 Γ (conjL2 Γ (T₁.adjoint (conjL2 Γ y))) = _
    exact conjL2_invol _
  rw [h1, ContinuousLinearMap.adjoint_inner_left]

private lemma vnAnti_smul {Γ : Type*} [Group Γ] (c : ℂ)
    (T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    vnAnti Γ (c • T) = c • vnAnti Γ T := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℂ; intro x
  rw [vnAnti_inner, smul_apply, inner_smul_right,
      smul_apply, inner_smul_right, vnAnti_inner]

private lemma vnAnti_leftReg {Γ : Type*} [Group Γ] (g : Γ) :
    vnAnti Γ (leftReg Γ g) = leftReg Γ g⁻¹ := by
  apply ContinuousLinearMap.ext; intro y
  ext k
  change star ((leftReg Γ g).adjoint (conjL2 Γ y) k) = leftReg Γ g⁻¹ y k
  rw [leftReg_adjoint, leftReg_apply, conjL2_apply, leftReg_apply, star_star]

private lemma vnAnti_rightReg {Γ : Type*} [Group Γ] (g : Γ) :
    vnAnti Γ (rightReg Γ g) = rightReg Γ g⁻¹ := by
  apply ContinuousLinearMap.ext; intro y
  ext k
  change star ((rightReg Γ g).adjoint (conjL2 Γ y) k) = rightReg Γ g⁻¹ y k
  rw [rightReg_adjoint, rightReg_apply, conjL2_apply, rightReg_apply, star_star]

private lemma vnAnti_mem_groupVN {Γ : Type*} [Group Γ]
    {T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2} (hT : T ∈ groupVN Γ) :
    vnAnti Γ T ∈ groupVN Γ := by
  intro h
  have h1 := hT h⁻¹
  have h2 := congrArg (vnAnti Γ) h1
  change vnAnti Γ (T * rightReg Γ h⁻¹) = vnAnti Γ (rightReg Γ h⁻¹ * T) at h2
  rw [vnAnti_mul, vnAnti_mul, vnAnti_rightReg, inv_inv] at h2
  exact h2.symm

private lemma clm_sum_apply {Γ : Type*} [Group Γ] (s : Finset Γ)
    (F : Γ → (lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2))
    (f : lp (fun _ : Γ => ℂ) 2) (x : Γ) :
    (∑ k ∈ s, F k) f x = ∑ k ∈ s, F k f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_apply]
    change F a f x + (∑ k ∈ t, F k) f x = F a f x + ∑ k ∈ t, F k f x
    rw [ih]

private lemma lp_sum_apply {Γ : Type*} [Group Γ] (s : Finset Γ)
    (F : Γ → lp (fun _ : Γ => ℂ) 2) (x : Γ) :
    (∑ k ∈ s, F k) x = ∑ k ∈ s, F k x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change F a x + (∑ k ∈ t, F k) x = F a x + ∑ k ∈ t, F k x
    rw [ih]

end OMA.P_mo_345844

open OMA.P_mo_345844

theorem OMA.solution : type_of% @OMA.S_mo_345844.main := by
  intro Γ _ _
  refine ⟨leftReg_mem_groupVN, ?_, ?_, ?_, ?_, ?_, vnAnti_mul, vnAnti_smul, vnAnti_leftReg⟩
  · -- Factor criterion: Z(LΓ) = ℂ · 1 ↔ IsICC Γ
    constructor
    · intro hfac g hgne
      by_contra hfin
      have hCfin : Set.Finite { k : Γ | ∃ h : Γ, h * g * h⁻¹ = k } := Set.not_infinite.mp hfin
      let C : Finset Γ := hCfin.toFinset
      have hmemC : ∀ k : Γ, k ∈ C ↔ ∃ h : Γ, h * g * h⁻¹ = k := fun k => hCfin.mem_toFinset
      have hconjC : ∀ x k : Γ, x * k * x⁻¹ ∈ C ↔ k ∈ C := by
        intro x k
        rw [hmemC, hmemC]
        constructor
        · rintro ⟨h, hh⟩
          refine ⟨x⁻¹ * h, ?_⟩
          have h' := congrArg (fun t => x⁻¹ * t * x) hh
          simpa [mul_assoc] using h'
        · rintro ⟨h, hh⟩; exact ⟨x * h, by rw [← hh]; group⟩
      let z : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 := ∑ k ∈ C, leftReg Γ k
      have hz_mem : z ∈ groupVN Γ :=
        Subalgebra.sum_mem (groupVN Γ) (fun k _ => leftReg_mem_groupVN k)
      have hz_center : ∀ S ∈ groupVN Γ, z * S = S * z := by
        intro S hS
        apply eq_of_apply_delta1 ((groupVN Γ).mul_mem hz_mem hS) ((groupVN Γ).mul_mem hS hz_mem)
        ext x
        have hSz : S (z (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) x =
            ∑ k ∈ C, S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) (x * k⁻¹) := by
          change S ((∑ k ∈ C, leftReg Γ k) (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) x = _
          rw [sum_apply, map_sum, lp_sum_apply]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [leftReg_single, mul_one]
          have hk : lp.single (E := fun _ : Γ => ℂ) 2 k (1 : ℂ) =
              rightReg Γ k⁻¹ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) := by
            rw [rightReg_single, inv_inv, one_mul]
          rw [hk]
          exact congrArg (fun T => T (lp.single (E := fun _ : Γ => ℂ) 2 1 1) x) (hS k⁻¹)
        have hzS : z (S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) x =
            ∑ k ∈ C, S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) (k⁻¹ * x) := by
          change (∑ k ∈ C, leftReg Γ k) (S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) x = _
          rw [clm_sum_apply]; rfl
        change z (S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) x =
          S (z (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) x
        rw [hzS, hSz]
        refine Finset.sum_bij (fun k _ => x⁻¹ * k * x) ?_ ?_ ?_ ?_
        · intro k hk
          have := (hconjC x⁻¹ k).mpr hk
          simpa using this
        · intro k₁ _ k₂ _ heq
          have h' := congrArg (fun t => x * t * x⁻¹) heq
          simpa [mul_assoc] using h'
        · intro k hk
          exact ⟨x * k * x⁻¹, (hconjC x k).mpr hk, by group⟩
        · intro k _
          congr 1; group
      obtain ⟨c, hc⟩ := hfac z hz_mem hz_center
      have hcg : (z (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) g =
          ((c • (1 : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2))
            (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) g :=
        congrArg (fun T => T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g) hc
      have hrhs : ((c • (1 : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2))
          (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) g = 0 := by
        rw [smul_apply, one_apply_eq_self]
        simp [lp.single_apply, hgne]
      have hlhs : (z (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) g = 1 := by
        change (∑ k ∈ C, leftReg Γ k) (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g = 1
        rw [clm_sum_apply, Finset.sum_eq_single g]
        · rw [leftReg_single, mul_one]; simp [lp.single_apply]
        · intro k _ hkg; rw [leftReg_single, mul_one, lp.single_apply, Pi.single_eq_of_ne hkg.symm]
        · intro hnot; exact absurd ((hmemC g).mpr ⟨1, by group⟩) hnot
      rw [hlhs, hrhs] at hcg
      exact one_ne_zero hcg
    · intro hicc T hT hcenter
      set ξ : lp (fun _ : Γ => ℂ) 2 := T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))
      have hconj_eq : ∀ h g : Γ, ξ (h * g * h⁻¹) = ξ g := by
        intro h g
        have hcomm := congrArg (fun S => S (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))
          (hcenter (leftReg Γ h) (leftReg_mem_groupVN h))
        have hl : T (leftReg Γ h (rightReg Γ h (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))) =
            leftReg Γ h (rightReg Γ h (T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))) := by
          calc T (leftReg Γ h (rightReg Γ h (lp.single (E := fun _ : Γ => ℂ) 2 1 1)))
              = T (rightReg Γ h (leftReg Γ h (lp.single (E := fun _ : Γ => ℂ) 2 1 1))) := by
                congr 1; ext k; simp [leftReg_apply, rightReg_apply, mul_assoc]
            _ = rightReg Γ h (T (leftReg Γ h (lp.single (E := fun _ : Γ => ℂ) 2 1 1))) :=
                congrArg (fun S => S (leftReg Γ h (lp.single (E := fun _ : Γ => ℂ) 2 1 1))) (hT h)
            _ = rightReg Γ h (leftReg Γ h (T (lp.single (E := fun _ : Γ => ℂ) 2 1 1))) :=
                congrArg (rightReg Γ h) hcomm
            _ = leftReg Γ h (rightReg Γ h (T (lp.single (E := fun _ : Γ => ℂ) 2 1 1))) := by
                ext k; simp [leftReg_apply, rightReg_apply, mul_assoc]
        have hfix : leftReg Γ h (rightReg Γ h (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) =
            lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ) := by
          rw [rightReg_single, leftReg_single]; congr 1; group
        rw [hfix] at hl
        have heval := congrArg (fun f : lp (fun _ : Γ => ℂ) 2 => f (h * g * h⁻¹)) hl
        change ξ (h * g * h⁻¹) = ξ (h⁻¹ * (h * g * h⁻¹) * h) at heval
        have hsimp : h⁻¹ * (h * g * h⁻¹) * h = g := by group
        rwa [hsimp] at heval
      have hξ_zero : ∀ g : Γ, g ≠ 1 → ξ g = 0 := by
        intro g hgne
        by_contra hne
        have hsumm : Summable (fun k : Γ => ‖ξ k‖ ^ (2 : ℝ)) := by
          have hm : Memℓp (ξ : Γ → ℂ) 2 := lp.memℓp ξ
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
          simpa using hm
        have hpos : 0 < ‖ξ g‖ ^ (2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) 2
        have hev : ∀ᶠ k : Γ in Filter.cofinite, ‖ξ k‖ ^ (2 : ℝ) < ‖ξ g‖ ^ (2 : ℝ) :=
          hsumm.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
        have hfin : { k : Γ | ‖ξ g‖ ^ (2 : ℝ) ≤ ‖ξ k‖ ^ (2 : ℝ) }.Finite := by
          simpa only [not_lt] using Filter.eventually_cofinite.mp hev
        refine hicc g hgne (hfin.subset ?_)
        rintro k ⟨h, rfl⟩
        change ‖ξ g‖ ^ (2 : ℝ) ≤ ‖ξ (h * g * h⁻¹)‖ ^ (2 : ℝ)
        rw [hconj_eq h g]
      refine ⟨ξ 1, ?_⟩
      apply eq_of_apply_delta1 hT ((groupVN Γ).algebraMap_mem (ξ 1))
      ext g
      change ξ g = ξ 1 * (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)) g
      by_cases hg : g = 1
      · subst hg; simp [lp.single_apply]
      · simp [lp.single_apply, hg, hξ_zero g hg]
  · -- τ(1) = 1
    unfold vnTrace
    rw [one_apply_eq_self, inner_single_left, star_one, one_mul]
    simp [lp.single_apply]
  · -- τ(T₁ T₂) = τ(T₂ T₁)
    intro T₁ h₁ T₂ h₂
    unfold vnTrace
    change inner ℂ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)
        (T₁ (T₂ (lp.single (E := fun _ : Γ => ℂ) 2 1 1))) =
      inner ℂ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)
        (T₂ (T₁ (lp.single (E := fun _ : Γ => ℂ) 2 1 1)))
    have hrewrite : ∀ (A B : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2),
        A ∈ groupVN Γ →
        inner ℂ (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))
          (A (B (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))) =
        ∑' g : Γ, A (lp.single (E := fun _ : Γ => ℂ) 2 1 1) g⁻¹ *
          B (lp.single (E := fun _ : Γ => ℂ) 2 1 1) g := by
      intro A B hA
      rw [← ContinuousLinearMap.adjoint_inner_left A, lp.inner_eq_tsum]
      refine tsum_congr (fun g => ?_)
      rw [RCLike.inner_apply, mul_comm, show starRingEnd ℂ _ = star _ from rfl,
          adjoint_delta1_apply hA g]
    rw [hrewrite T₁ T₂ h₁, hrewrite T₂ T₁ h₂]
    have he := (Equiv.inv Γ).tsum_eq (fun g : Γ =>
      T₁ (lp.single (E := fun _ : Γ => ℂ) 2 1 1) g⁻¹ *
      T₂ (lp.single (E := fun _ : Γ => ℂ) 2 1 1) g)
    rw [← he]
    refine tsum_congr (fun g => ?_)
    simp [mul_comm]
  · -- Positivity & faithfulness of τ
    intro T hT
    have heq : vnTrace Γ (T.adjoint * T) =
        inner ℂ (T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ)))
                (T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))) := by
      unfold vnTrace
      exact ContinuousLinearMap.adjoint_inner_right T _ _
    constructor
    · rw [heq, inner_self_eq_norm_sq_to_K]
      change 0 ≤ ((‖T (lp.single (E := fun _ : Γ => ℂ) 2 1 (1 : ℂ))‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      positivity
    · intro h0
      rw [heq, inner_self_eq_zero] at h0
      exact eq_of_apply_delta1 hT (groupVN Γ).zero_mem h0
  · -- Properties of vnAnti on LΓ
    intro T hT
    refine ⟨vnAnti_mem_groupVN hT, vnAnti_invol T, ?_⟩
    unfold vnTrace
    rw [vnAnti_inner, conjL2_single, star_one]
