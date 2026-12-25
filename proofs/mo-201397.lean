import OMAStatements.S_mo_201397
import Mathlib

open OMA.S_mo_201397 CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_201397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ C _ F a c
    exact ⟨{
      toFun := fun η => η.app (op a) (𝟙 a)
      invFun := fun f =>
        { app := fun b => TypeCat.ofHom (fun g => F.map g ≫ f)
          naturality := fun b b' h => by
            apply ConcreteCategory.hom_ext; intro g
            change F.map (h.unop ≫ g) ≫ f = F.map h.unop ≫ F.map g ≫ f
            rw [F.map_comp, Category.assoc] }
      left_inv := fun η => by
        apply NatTrans.ext; funext b; apply ConcreteCategory.hom_ext; intro g
        have hnat := ConcreteCategory.congr_hom (η.naturality g.op) (𝟙 a)
        change η.app b (g ≫ 𝟙 a) = F.map g ≫ η.app (op a) (𝟙 a) at hnat
        rw [Category.comp_id] at hnat
        exact hnat.symm
      right_inv := fun f => by
        change F.map (𝟙 a) ≫ f = f
        rw [F.map_id, Category.id_comp]
    }⟩
  · intro n i j hij
    exact SimplexCategory.δ_comp_δ hij
  · intro A _ C _ F L adj a
    let hrep : ∀ c : C, (L.obj (yoneda.obj a) ⟶ c) ≃ (F.obj a ⟶ c) := fun c =>
      (adj.homEquiv (yoneda.obj a) c).trans {
        toFun := fun η => η.app (op a) (𝟙 a)
        invFun := fun f =>
          { app := fun b => TypeCat.ofHom (fun g => F.map g ≫ f)
            naturality := fun b b' h => by
              apply ConcreteCategory.hom_ext; intro g
              change F.map (h.unop ≫ g) ≫ f = F.map h.unop ≫ F.map g ≫ f
              rw [F.map_comp, Category.assoc] }
        left_inv := fun η => by
          apply NatTrans.ext; funext b; apply ConcreteCategory.hom_ext; intro g
          have hnat := ConcreteCategory.congr_hom (η.naturality g.op) (𝟙 a)
          change η.app b (g ≫ 𝟙 a) = F.map g ≫ η.app (op a) (𝟙 a) at hnat
          rw [Category.comp_id] at hnat
          exact hnat.symm
        right_inv := fun f => by
          change F.map (𝟙 a) ≫ f = f
          rw [F.map_id, Category.id_comp]
      }
    have hnat_right : ∀ {c c' : C} (k : L.obj (yoneda.obj a) ⟶ c) (m : c ⟶ c'),
        hrep c' (k ≫ m) = hrep c k ≫ m := by
      intro c c' k m
      change (adj.homEquiv (yoneda.obj a) c' (k ≫ m)).app (op a) (𝟙 a) =
        (adj.homEquiv (yoneda.obj a) c k).app (op a) (𝟙 a) ≫ m
      rw [adj.homEquiv_naturality_right]
      rfl
    let homF : L.obj (yoneda.obj a) ⟶ F.obj a := (hrep (F.obj a)).symm (𝟙 (F.obj a))
    let invF : F.obj a ⟶ L.obj (yoneda.obj a) := hrep (L.obj (yoneda.obj a)) (𝟙 (L.obj (yoneda.obj a)))
    refine ⟨{
      hom := homF
      inv := invF
      hom_inv_id := by
        apply (hrep (L.obj (yoneda.obj a))).injective
        rw [hnat_right homF invF, show hrep (F.obj a) homF = 𝟙 (F.obj a) from
          Equiv.apply_symm_apply _ _, Category.id_comp]
      inv_hom_id := by
        have h := hnat_right (𝟙 (L.obj (yoneda.obj a))) homF
        rw [Category.id_comp] at h
        rw [show invF ≫ homF = hrep (F.obj a) homF from h.symm]
        exact Equiv.apply_symm_apply _ _
    }⟩
  · intro C _ _
    exact ⟨{
      toFun := fun d => ⟨d.x0, d.x1, d.x2, d.f01, d.f12, d.f02, ⟨d.cell⟩⟩
      invFun := fun ⟨x0, x1, x2, f01, f12, f02, ⟨hc⟩⟩ => ⟨x0, x1, x2, f01, f12, f02, hc⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, ⟨_⟩⟩ => rfl
    }⟩
