import OMAStatements.S_mo_355788

namespace MO355788Proof

private def conjKer {F π : Type} [Group F] [Group π] (φ : F →* π) (x : F) :
    φ.ker →* φ.ker where
  toFun k :=
    ⟨x * k.1 * x⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    simp [mul_assoc]

private lemma conjKer_one {F π : Type} [Group F] [Group π] (φ : F →* π) :
    conjKer φ 1 = MonoidHom.id φ.ker := by
  ext k
  simp [conjKer]

private lemma conjKer_mul {F π : Type} [Group F] [Group π] (φ : F →* π) (x y : F) :
    conjKer φ (x * y) = (conjKer φ x).comp (conjKer φ y) := by
  ext k
  simp [conjKer, mul_assoc]

private def conjAb {F π : Type} [Group F] [Group π] (φ : F →* π) :
    F →* MulAut (Abelianization φ.ker) where
  toFun x :=
    { toFun := Abelianization.map (conjKer φ x)
      invFun := Abelianization.map (conjKer φ x⁻¹)
      left_inv := by
        intro a
        have hcomp : (Abelianization.map (conjKer φ x⁻¹)).comp
            (Abelianization.map (conjKer φ x)) = MonoidHom.id _ := by
          apply Abelianization.hom_ext
          ext k
          simp [conjKer, mul_assoc]
        exact DFunLike.congr_fun hcomp a
      right_inv := by
        intro a
        have hcomp : (Abelianization.map (conjKer φ x)).comp
            (Abelianization.map (conjKer φ x⁻¹)) = MonoidHom.id _ := by
          apply Abelianization.hom_ext
          ext k
          simp [conjKer, mul_assoc]
        exact DFunLike.congr_fun hcomp a
      map_mul' := map_mul (Abelianization.map (conjKer φ x)) }
  map_one' := by
    apply MulEquiv.ext
    intro a
    have hcomp : Abelianization.map (conjKer φ 1) = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      ext k
      simp [conjKer]
    exact DFunLike.congr_fun hcomp a
  map_mul' x y := by
    apply MulEquiv.ext
    intro a
    have hcomp : Abelianization.map (conjKer φ (x * y)) =
        (Abelianization.map (conjKer φ x)).comp (Abelianization.map (conjKer φ y)) := by
      apply Abelianization.hom_ext
      ext k
      simp [conjKer, mul_assoc]
    exact DFunLike.congr_fun hcomp a

private lemma conjAb_of_mem_ker {F π : Type} [Group F] [Group π] (φ : F →* π)
    {x : F} (hx : x ∈ φ.ker) : conjAb φ x = 1 := by
  apply MulEquiv.ext
  intro a
  have hcomp : Abelianization.map (conjKer φ x) = MonoidHom.id _ := by
    apply Abelianization.hom_ext
    ext k
    let x' : φ.ker := ⟨x, hx⟩
    have hmul : conjKer φ x k = x' * k * x'⁻¹ := by
      apply Subtype.ext
      rfl
    change Abelianization.of (conjKer φ x k) = Abelianization.of k
    rw [hmul, map_mul, map_mul, map_inv, mul_comm (Abelianization.of x') (Abelianization.of k),
      mul_assoc, mul_inv_cancel, mul_one]
  exact DFunLike.congr_fun hcomp a

private theorem main_proof :
    ∀ {F π : Type} [Group F] [Group π] (φ : F →* π),
      Function.Surjective φ →
      ∃! ρ : π →* MulAut (Abelianization φ.ker),
        ∀ (x : F) (k : φ.ker),
          ρ (φ x) (Abelianization.of k) =
            Abelianization.of
              ⟨x * k.1 * x⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩ := by
  intro F π _ _ φ hsurj
  have hwd : ∀ x y : F, φ x = φ y → conjAb φ x = conjAb φ y := by
    intro x y hxy
    have hker : x⁻¹ * y ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
    have h1 : conjAb φ (x⁻¹ * y) = 1 := conjAb_of_mem_ker φ hker
    rw [map_mul, map_inv] at h1
    exact inv_mul_eq_one.mp h1
  let ρ : π →* MulAut (Abelianization φ.ker) :=
    { toFun := fun g => conjAb φ (Classical.choose (hsurj g))
      map_one' := by
        have h1 : φ (Classical.choose (hsurj 1)) = φ 1 := by
          rw [Classical.choose_spec (hsurj 1), map_one]
        rw [hwd _ _ h1, map_one]
      map_mul' := fun g₁ g₂ => by
        have hm : φ (Classical.choose (hsurj (g₁ * g₂))) =
            φ (Classical.choose (hsurj g₁) * Classical.choose (hsurj g₂)) := by
          rw [Classical.choose_spec (hsurj (g₁ * g₂)), map_mul,
            Classical.choose_spec (hsurj g₁), Classical.choose_spec (hsurj g₂)]
        rw [hwd _ _ hm, map_mul] }
  have hρ_eq : ∀ x : F, ρ (φ x) = conjAb φ x := by
    intro x
    exact hwd _ _ (Classical.choose_spec (hsurj (φ x)))
  refine ⟨ρ, ?_, ?_⟩
  · intro x k
    rw [hρ_eq x]
    rfl
  · intro ρ' hρ'
    apply MonoidHom.ext
    intro g
    obtain ⟨x, rfl⟩ := hsurj g
    apply MulEquiv.ext
    intro a
    have hcomp : (ρ' (φ x)).toMonoidHom = (ρ (φ x)).toMonoidHom := by
      apply Abelianization.hom_ext
      apply MonoidHom.ext
      intro k
      change ρ' (φ x) (Abelianization.of k) = ρ (φ x) (Abelianization.of k)
      rw [hρ' x k, hρ_eq x]
      rfl
    exact DFunLike.congr_fun hcomp a

end MO355788Proof

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := MO355788Proof.main_proof
