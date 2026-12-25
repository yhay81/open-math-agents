import OMAStatements.S_mo_451728
import Mathlib

open OMA.S_mo_451728 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_451728.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ F
    refine ⟨{
      smul := fun g x => F.map g x
      one_smul := fun x => by
        change F.map (𝟙 (SingleObj.star G)) x = x
        rw [F.map_id]; rfl
      mul_smul := fun g h x => by
        change F.map (CategoryTheory.CategoryStruct.comp
          (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g) x =
          F.map g (F.map h x)
        rw [F.map_comp]; rfl
    }, fun _ _ => rfl⟩
  · intro G _ F F'
    exact ⟨{
      toFun := fun η => ⟨η.app (SingleObj.star G), fun g x => by
        have h := @NatTrans.naturality _ _ _ _ _ _ η (SingleObj.star G) (SingleObj.star G) g
        exact ConcreteCategory.congr_hom h x⟩
      invFun := fun ⟨f, hf⟩ =>
        { app := fun _ => TypeCat.ofHom f
          naturality := fun _ _ g => by
            apply ConcreteCategory.hom_ext
            intro x
            exact hf g x }
      left_inv := fun η => by
        apply NatTrans.ext; funext X; cases X; rfl
      right_inv := fun ⟨_, _⟩ => rfl
    }⟩
  · intro G _
    let reg : SingleObj G ⥤ Type _ :=
      { obj := fun _ => G
        map := fun g => TypeCat.ofHom (fun x => g * x)
        map_id := fun _ => by apply ConcreteCategory.hom_ext; intro x; exact one_mul x
        map_comp := fun g h => by
          apply ConcreteCategory.hom_ext; intro x
          change (h * g) * x = h * (g * x)
          rw [mul_assoc] }
    have hact : ∀ (α : Aut (fiberFunctor G)) (F : SingleObj G ⥤ Type _)
        (x : F.obj (SingleObj.star G)),
        α.hom.app F x = F.map (α.hom.app reg (1 : G)) x := by
      intro α F x
      let ev : reg ⟶ F :=
        { app := fun _ => TypeCat.ofHom (fun h => F.map h x)
          naturality := fun _ _ g => by
            apply ConcreteCategory.hom_ext; intro h
            change F.map (CategoryTheory.CategoryStruct.comp
              (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g) x =
              F.map g (F.map h x)
            rw [F.map_comp]; rfl }
      have hnat := ConcreteCategory.congr_hom (α.hom.naturality ev) (1 : G)
      change α.hom.app F (F.map (1 : G) x) = F.map (α.hom.app reg (1 : G)) x at hnat
      have h1 : F.map (1 : G) x = x := by
        change F.map (𝟙 (SingleObj.star G)) x = x; rw [F.map_id]; rfl
      rw [h1] at hnat
      exact hnat
    let toG : Aut (fiberFunctor G) → G := fun α => α.hom.app reg (1 : G)
    let ofG : G → Aut (fiberFunctor G) := fun g =>
      { hom :=
          { app := fun F => TypeCat.ofHom (fun x => F.map g x)
            naturality := fun F F' η => by
              apply ConcreteCategory.hom_ext; intro x
              exact (ConcreteCategory.congr_hom (η.naturality g) x).symm }
        inv :=
          { app := fun F => TypeCat.ofHom (fun x => F.map g⁻¹ x)
            naturality := fun F F' η => by
              apply ConcreteCategory.hom_ext; intro x
              exact (ConcreteCategory.congr_hom (η.naturality (g⁻¹ : SingleObj.star G ⟶ SingleObj.star G)) x).symm }
        hom_inv_id := by
          apply NatTrans.ext; funext F
          apply ConcreteCategory.hom_ext; intro x
          change F.map g⁻¹ (F.map g x) = x
          change (F.map g ≫ F.map g⁻¹) x = x
          rw [← F.map_comp]
          change F.map (g⁻¹ * g) x = x
          rw [inv_mul_cancel]
          change F.map (𝟙 (SingleObj.star G)) x = x; rw [F.map_id]; rfl
        inv_hom_id := by
          apply NatTrans.ext; funext F
          apply ConcreteCategory.hom_ext; intro x
          change F.map g (F.map g⁻¹ x) = x
          change (F.map g⁻¹ ≫ F.map g) x = x
          rw [← F.map_comp]
          change F.map (g * g⁻¹) x = x
          rw [mul_inv_cancel]
          change F.map (𝟙 (SingleObj.star G)) x = x; rw [F.map_id]; rfl }
    refine ⟨{
      toFun := toG
      invFun := ofG
      left_inv := fun α => by
        apply Aut.ext
        apply NatTrans.ext; funext F
        apply ConcreteCategory.hom_ext; intro x
        exact (hact α F x).symm
      right_inv := fun g => by
        change g * 1 = g
        exact mul_one g
      map_mul' := fun α β => by
        let x1 : reg.obj (SingleObj.star G) := (1 : G)
        change (α * β).hom.app reg x1 =
          (show G from α.hom.app reg x1) * (show G from β.hom.app reg x1)
        change α.hom.app reg (β.hom.app reg x1) =
          (show G from α.hom.app reg x1) * (show G from β.hom.app reg x1)
        rw [hact α reg (β.hom.app reg x1)]
        rfl
    }⟩
  · intro G H _ _ e
    let φ : SingleObj G ⥤ SingleObj H :=
      { obj := fun _ => SingleObj.star H
        map := fun g => e g
        map_id := fun _ => map_one e
        map_comp := fun g h => map_mul e h g }
    let ψ : SingleObj H ⥤ SingleObj G :=
      { obj := fun _ => SingleObj.star G
        map := fun h => e.symm h
        map_id := fun _ => map_one e.symm
        map_comp := fun h1 h2 => map_mul e.symm h2 h1 }
    let eqv : SingleObj G ≌ SingleObj H :=
      { functor := φ
        inverse := ψ
        unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => by change (1 : G) * _ = e.symm (e _) * 1; simp)
        counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => by change (1 : H) * e (e.symm _) = _ * 1; simp)
        functor_unitIso_comp := fun X => by cases X; dsimp; rw [φ.map_id, Category.comp_id] }
    exact ⟨eqv.congrLeft⟩
