import OMAStatements.S_mo_471802

open CategoryTheory MonoidalCategory Limits OMA.S_mo_471802

private def tensorPowAddIso {C : Type} [Category C] [MonoidalCategory C] (X : C) :
    ∀ n m : ℕ, tensorPow X (n + m) ≅ tensorPow X n ⊗ tensorPow X m
  | 0, m =>
    eqToIso (congrArg (tensorPow X) (Nat.zero_add m)) ≪≫ (λ_ (tensorPow X m)).symm
  | n + 1, m =>
    eqToIso (congrArg (tensorPow X) (Nat.succ_add n m)) ≪≫
      (Iso.refl X ⊗ᵢ tensorPowAddIso X n m) ≪≫ (α_ X (tensorPow X n) (tensorPow X m)).symm

private lemma tensorPowMap_eqToIso_assoc {C : Type} [Category C] [MonoidalCategory C]
    {A B Z : C} (f : A ⟶ B) {p q : ℕ} (h : p = q) (g : tensorPow B q ⟶ Z) :
    (eqToIso (congrArg (tensorPow A) h)).inv ≫ tensorPowMap f p ≫
      (eqToIso (congrArg (tensorPow B) h)).hom ≫ g = tensorPowMap f q ≫ g := by
  subst h
  simp

private lemma tensorPowAddIso_natural {C : Type} [Category C] [MonoidalCategory C]
    {A B : C} (f : A ⟶ B) :
    ∀ n m : ℕ,
      (tensorPowAddIso A n m).inv ≫ tensorPowMap f (n + m) ≫ (tensorPowAddIso B n m).hom =
        tensorPowMap f n ⊗ₘ tensorPowMap f m
  | 0, m => by
    dsimp only [tensorPowAddIso, tensorPow, tensorPowMap]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
    rw [tensorPowMap_eqToIso_assoc f (Nat.zero_add m), id_tensorHom,
      leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  | n + 1, m => by
    have ih := tensorPowAddIso_natural f n m
    dsimp only [tensorPowAddIso]
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    rw [tensorPowMap_eqToIso_assoc f (Nat.succ_add n m)]
    dsimp only [tensorPow, tensorPowMap]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Iso.refl_inv, Iso.refl_hom, tensorIso_inv, tensorIso_hom, Category.assoc]
    change (α_ A (tensorPow A n) (tensorPow A m)).hom ≫
      (𝟙 A ⊗ₘ (tensorPowAddIso A n m).inv) ≫
      (f ⊗ₘ tensorPowMap f (n + m)) ≫
      (𝟙 B ⊗ₘ (tensorPowAddIso B n m).hom) ≫
      (α_ B (tensorPow B n) (tensorPow B m)).inv =
      (f ⊗ₘ tensorPowMap f n) ⊗ₘ tensorPowMap f m
    have hmid : (𝟙 A ⊗ₘ (tensorPowAddIso A n m).inv) ≫
        (f ⊗ₘ tensorPowMap f (n + m)) ≫
        (𝟙 B ⊗ₘ (tensorPowAddIso B n m).hom) =
        f ⊗ₘ (tensorPowMap f n ⊗ₘ tensorPowMap f m) := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
        tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, ih]
    calc (α_ A (tensorPow A n) (tensorPow A m)).hom ≫
          (𝟙 A ⊗ₘ (tensorPowAddIso A n m).inv) ≫
          (f ⊗ₘ tensorPowMap f (n + m)) ≫
          (𝟙 B ⊗ₘ (tensorPowAddIso B n m).hom) ≫
          (α_ B (tensorPow B n) (tensorPow B m)).inv
        = (α_ A (tensorPow A n) (tensorPow A m)).hom ≫
          (((𝟙 A ⊗ₘ (tensorPowAddIso A n m).inv) ≫
            (f ⊗ₘ tensorPowMap f (n + m)) ≫
            (𝟙 B ⊗ₘ (tensorPowAddIso B n m).hom)) ≫
            (α_ B (tensorPow B n) (tensorPow B m)).inv) := by simp [Category.assoc]
      _ = (α_ A (tensorPow A n) (tensorPow A m)).hom ≫
          (f ⊗ₘ (tensorPowMap f n ⊗ₘ tensorPowMap f m)) ≫
          (α_ B (tensorPow B n) (tensorPow B m)).inv := by rw [hmid]
      _ = (f ⊗ₘ tensorPowMap f n) ⊗ₘ tensorPowMap f m := by
            rw [associator_inv_naturality, Iso.hom_inv_id_assoc]

private def tensorPowMulIso {C : Type} [Category C] [MonoidalCategory C] (X : C) :
    ∀ n k : ℕ, tensorPow (tensorPow X k) n ≅ tensorPow X (n * k)
  | 0, k =>
    eqToIso (congrArg (tensorPow X) (Nat.zero_mul k).symm)
  | n + 1, k =>
    (Iso.refl (tensorPow X k) ⊗ᵢ tensorPowMulIso X n k) ≪≫
      (tensorPowAddIso X k (n * k)).symm ≪≫
      eqToIso (congrArg (tensorPow X) (by rw [Nat.succ_mul, Nat.add_comm]))

private lemma whiskerLeft_zero_of_iso {C : Type} [Category C] [MonoidalCategory C]
    [HasZeroMorphisms C] {A B X Y : C} (e : A ≅ B) {g : X ⟶ Y}
    (hg : 𝟙 A ⊗ₘ g = 0) : 𝟙 B ⊗ₘ g = 0 := by
  have h1 : 𝟙 B ⊗ₘ g = (e.inv ⊗ₘ 𝟙 X) ≫ (𝟙 A ⊗ₘ g) ≫ (e.hom ⊗ₘ 𝟙 Y) := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id, Category.comp_id]
  rw [h1, hg, zero_comp, comp_zero]

theorem OMA.solution : type_of% @OMA.S_mo_471802.main := by
  intro C _ _ _ hzero S X k hk f ⟨m, N, hN⟩
  let n := N
  have hle : N ≤ n * k := Nat.le_mul_of_pos_right N hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
  have hzero_nk : 𝟙 (tensorPow S (n * k)) ⊗ₘ tensorPowMap f m = 0 := by
    have hdN : 𝟙 (tensorPow S d ⊗ tensorPow S N) ⊗ₘ tensorPowMap f m = 0 := by
      have h1 : 𝟙 (tensorPow S d ⊗ tensorPow S N) ⊗ₘ tensorPowMap f m =
          (α_ (tensorPow S d) (tensorPow S N) (tensorPow (tensorPow S k) m)).hom ≫
            (𝟙 (tensorPow S d) ⊗ₘ (𝟙 (tensorPow S N) ⊗ₘ tensorPowMap f m)) ≫
            (α_ (tensorPow S d) (tensorPow S N) (tensorPow X m)).inv := by
        rw [← id_tensorHom_id, associator_inv_naturality, Iso.hom_inv_id_assoc]
      rw [h1, hN, hzero, zero_comp, comp_zero]
    have e : tensorPow S d ⊗ tensorPow S N ≅ tensorPow S (n * k) :=
      (tensorPowAddIso S d N).symm ≪≫ eqToIso (congrArg (tensorPow S) hd.symm)
    exact whiskerLeft_zero_of_iso e hdN
  have hzero_pow : 𝟙 (tensorPow (tensorPow S k) n) ⊗ₘ tensorPowMap f m = 0 :=
    whiskerLeft_zero_of_iso (tensorPowMulIso S n k).symm hzero_nk
  refine ⟨n + m, ?_⟩
  have hprod : tensorPowMap f n ⊗ₘ tensorPowMap f m = 0 := by
    rw [tensorHom_def', ← id_tensorHom, hzero_pow, zero_comp]
  have hnat := tensorPowAddIso_natural f n m
  rw [hprod] at hnat
  have hcancel : tensorPowMap f (n + m) =
      (tensorPowAddIso (tensorPow S k) n m).hom ≫
        ((tensorPowAddIso (tensorPow S k) n m).inv ≫
          tensorPowMap f (n + m) ≫
          (tensorPowAddIso X n m).hom) ≫
        (tensorPowAddIso X n m).inv := by
    simp [Category.assoc]
  rw [hcancel, hnat, zero_comp, comp_zero]
