import OMAStatements.S_mo_385059

open CategoryTheory OMA.S_mo_385059

theorem OMA.solution : type_of% @OMA.S_mo_385059.main := by
  have hret : ∀ (k G : Type) [CommRing k] [Group G] (A B : Rep k G) (i : A ⟶ B) (r : B ⟶ A),
      i ≫ r = 𝟙 A →
      ∀ n : ℕ, Function.Injective ((groupCohomology.functor k G n).map i).hom := by
    intro k G _ _ A B i r hir n x y hxy
    let F := groupCohomology.functor k G n
    have hcomp : F.map i ≫ F.map r = 𝟙 (F.obj A) := by
      rw [← F.map_comp, hir, F.map_id]
    have hx : (F.map r).hom ((F.map i).hom x) = x := by
      have h := congrArg (fun f : F.obj A ⟶ F.obj A => f.hom x) hcomp
      simpa using h
    have hy : (F.map r).hom ((F.map i).hom y) = y := by
      have h := congrArg (fun f : F.obj A ⟶ F.obj A => f.hom y) hcomp
      simpa using h
    rw [← hx, ← hy, hxy]
  refine ⟨hret, ?_⟩
  intro k G C _ _ _ A x₀ hfix n
  let evalHom : funRep (C := C) A ⟶ A :=
    Rep.ofHom
      ({ toFun := fun (f : C → A.V) => f x₀
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         isIntertwining' := fun g => by
           ext f
           change A.ρ g (f (g⁻¹ • x₀)) = A.ρ g (f x₀)
           rw [hfix g⁻¹] } : Representation.IntertwiningMap (funRep (C := C) A).ρ A.ρ)
  have hir : constHom (C := C) A ≫ evalHom = 𝟙 A := by
    ext a
    rfl
  exact hret k G A (funRep (C := C) A) (constHom (C := C) A) evalHom hir n
