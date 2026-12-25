import OMAStatements.S_mo_425315
import Mathlib

namespace OMA.P_mo_425315

open OMA.S_mo_425315 CategoryTheory Limits

private lemma part_span_left_unit {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
    (X Y : 𝒞) (S : SpanObj X Y) :
    Nonempty (SpanIso (spanComp ⟨X, 𝟙 X, 𝟙 X⟩ S) S) := by
  refine ⟨{
    hom := ⟨pullback.snd (𝟙 X) S.f, pullback.condition.symm, rfl⟩
    inv := ⟨pullback.lift S.f (𝟙 S.S) (by rw [Category.comp_id, Category.id_comp]),
      by
        change pullback.lift S.f (𝟙 S.S) _ ≫ (pullback.fst (𝟙 X) S.f ≫ 𝟙 X) = S.f
        rw [pullback.lift_fst_assoc, Category.comp_id],
      by
        change pullback.lift S.f (𝟙 S.S) _ ≫ (pullback.snd (𝟙 X) S.f ≫ S.g) = S.g
        rw [pullback.lift_snd_assoc, Category.id_comp]⟩
    hom_inv := by
      change pullback.snd (𝟙 X) S.f ≫ pullback.lift S.f (𝟙 S.S) _ = 𝟙 (pullback (𝟙 X) S.f)
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        exact (pullback.condition (f := 𝟙 X) (g := S.f)).symm.trans (Category.comp_id _)
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp, Category.comp_id]
    inv_hom := pullback.lift_snd _ _ _ }⟩

private lemma part_span_right_unit {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
    (X Y : 𝒞) (S : SpanObj X Y) :
    Nonempty (SpanIso (spanComp S ⟨Y, 𝟙 Y, 𝟙 Y⟩) S) := by
  refine ⟨{
    hom := ⟨pullback.fst S.g (𝟙 Y), rfl, pullback.condition⟩
    inv := ⟨pullback.lift (𝟙 S.S) S.g (by rw [Category.id_comp, Category.comp_id]),
      by
        change pullback.lift (𝟙 S.S) S.g _ ≫ (pullback.fst S.g (𝟙 Y) ≫ S.f) = S.f
        rw [pullback.lift_fst_assoc, Category.id_comp],
      by
        change pullback.lift (𝟙 S.S) S.g _ ≫ (pullback.snd S.g (𝟙 Y) ≫ 𝟙 Y) = S.g
        rw [pullback.lift_snd_assoc, Category.comp_id]⟩
    hom_inv := by
      change pullback.fst S.g (𝟙 Y) ≫ pullback.lift (𝟙 S.S) S.g _ = 𝟙 (pullback S.g (𝟙 Y))
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        exact (pullback.condition (f := S.g) (g := 𝟙 Y)).trans (Category.comp_id _)
    inv_hom := pullback.lift_fst _ _ _ }⟩

private lemma part_span_units {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
    (X Y : 𝒞) (S : SpanObj X Y) :
    Nonempty (SpanIso (spanComp (spanId X) S) S) ∧
    Nonempty (SpanIso (spanComp S (spanId Y)) S) :=
  ⟨part_span_left_unit X Y S, part_span_right_unit X Y S⟩

private lemma part_span_assoc {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
    (X Y Z W : 𝒞) (S₁ : SpanObj X Y) (S₂ : SpanObj Y Z) (S₃ : SpanObj Z W) :
    Nonempty (SpanIso (spanComp (spanComp S₁ S₂) S₃) (spanComp S₁ (spanComp S₂ S₃))) := by
  let P₁₂ := pullback S₁.g S₂.f
  let P₂₃ := pullback S₂.g S₃.f
  let L := pullback (pullback.snd S₁.g S₂.f ≫ S₂.g) S₃.f
  let R := pullback S₁.g (pullback.fst S₂.g S₃.f ≫ S₂.f)
  let toR_23 : L ⟶ P₂₃ :=
    pullback.lift (pullback.fst _ _ ≫ pullback.snd S₁.g S₂.f) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  let toR : L ⟶ R :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst S₁.g S₂.f) toR_23
      (by
        dsimp only [toR_23]
        rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc])
  let toL_12 : R ⟶ P₁₂ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst S₂.g S₃.f)
      (by rw [pullback.condition, Category.assoc])
  let toL : R ⟶ L :=
    pullback.lift toL_12 (pullback.snd _ _ ≫ pullback.snd S₂.g S₃.f)
      (by
        dsimp only [toL_12]
        rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition, Category.assoc])
  refine ⟨{
    hom := ⟨toR,
      by
        change toR ≫ (pullback.fst S₁.g _ ≫ S₁.f) = pullback.fst _ S₃.f ≫ (pullback.fst S₁.g S₂.f ≫ S₁.f)
        dsimp only [toR]
        rw [pullback.lift_fst_assoc, Category.assoc],
      by
        change toR ≫ (pullback.snd S₁.g _ ≫ (pullback.snd S₂.g S₃.f ≫ S₃.g)) = pullback.snd _ S₃.f ≫ S₃.g
        dsimp only [toR, toR_23]
        rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc]⟩
    inv := ⟨toL,
      by
        change toL ≫ (pullback.fst _ S₃.f ≫ (pullback.fst S₁.g S₂.f ≫ S₁.f)) = pullback.fst S₁.g _ ≫ S₁.f
        dsimp only [toL, toL_12]
        rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc],
      by
        change toL ≫ (pullback.snd _ S₃.f ≫ S₃.g) = pullback.snd S₁.g _ ≫ (pullback.snd S₂.g S₃.f ≫ S₃.g)
        dsimp only [toL]
        rw [pullback.lift_snd_assoc, Category.assoc]⟩
    hom_inv := by
      change toR ≫ toL = 𝟙 L
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          dsimp only [toR]; rw [pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd]
          dsimp only [toR, toR_23]; rw [pullback.lift_snd_assoc, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        dsimp only [toR, toR_23]; rw [pullback.lift_snd_assoc, pullback.lift_snd]
    inv_hom := by
      change toL ≫ toR = 𝟙 R
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        dsimp only [toL, toL_12]; rw [pullback.lift_fst_assoc, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          dsimp only [toL, toL_12]; rw [pullback.lift_fst_assoc, pullback.lift_snd]
        · rw [Category.assoc, pullback.lift_snd]
          dsimp only [toL]; rw [pullback.lift_snd] }⟩

private lemma part_coh_units {R : Type u} [CommRing R] (A B : CohObj R) (M : CohHom A B) :
    Nonempty (Coh2Iso (cohComp (cohId A) M) M) ∧
    Nonempty (Coh2Iso (cohComp M (cohId B)) M) := by
  constructor
  · refine ⟨{
      e :=
        { toFun := fun p => p.1.2
          invFun := fun s => ⟨(M.f s, s), rfl⟩
          left_inv := fun ⟨⟨x, s⟩, h⟩ => by
            apply Subtype.ext
            exact Prod.ext h.symm rfl
          right_inv := fun _ => rfl }
      comm_f := fun ⟨⟨x, s⟩, h⟩ => h.symm
      comm_g := fun _ => rfl
      comm_φ := fun ⟨⟨x, s⟩, h⟩ a => by
        dsimp only [cohComp, cohId] at h a ⊢
        cases h
        rfl }⟩
  · refine ⟨{
      e :=
        { toFun := fun p => p.1.1
          invFun := fun s => ⟨(s, M.g s), rfl⟩
          left_inv := fun ⟨⟨s, y⟩, h⟩ => by
            apply Subtype.ext
            exact Prod.ext rfl h
          right_inv := fun _ => rfl }
      comm_f := fun _ => rfl
      comm_g := fun ⟨⟨s, y⟩, h⟩ => h
      comm_φ := fun ⟨⟨s, y⟩, h⟩ a => by
        dsimp only [cohComp, cohId] at h a ⊢
        cases h
        rfl }⟩

private lemma part_coh_assoc {R : Type u} [CommRing R] (A B C D : CohObj R)
    (M₁ : CohHom A B) (M₂ : CohHom B C) (M₃ : CohHom C D) :
    Nonempty (Coh2Iso (cohComp (cohComp M₁ M₂) M₃) (cohComp M₁ (cohComp M₂ M₃))) := by
  refine ⟨{
    e :=
      { toFun := fun ⟨⟨⟨⟨s₁, s₂⟩, h₁₂⟩, s₃⟩, h₂₃⟩ =>
          ⟨(s₁, ⟨(s₂, s₃), h₂₃⟩), h₁₂⟩
        invFun := fun ⟨⟨s₁, ⟨⟨s₂, s₃⟩, h₂₃⟩⟩, h₁₂⟩ =>
          ⟨(⟨(s₁, s₂), h₁₂⟩, s₃), h₂₃⟩
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩ => rfl }
    comm_f := fun _ => rfl
    comm_g := fun _ => rfl
    comm_φ := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ _ => rfl }⟩

private lemma part_coh_braid {R : Type u} [CommRing R] (A B : CohObj R) :
    ∃ (σ : (cohTensorObj A B).X ≃ (cohTensorObj B A).X),
      ∀ p : (cohTensorObj A B).X,
        letI := (cohTensorObj A B).addComm p
        letI := (cohTensorObj A B).mod p
        letI := (cohTensorObj B A).addComm (σ p)
        letI := (cohTensorObj B A).mod (σ p)
        Nonempty ((cohTensorObj A B).F p ≃ₗ[R] (cohTensorObj B A).F (σ p)) := by
  refine ⟨Equiv.prodComm A.X B.X, fun ⟨x, y⟩ => ?_⟩
  letI := A.addComm x; letI := A.mod x
  letI := B.addComm y; letI := B.mod y
  exact ⟨TensorProduct.comm R (A.F x) (B.F y)⟩

end OMA.P_mo_425315

theorem OMA.solution : type_of% @OMA.S_mo_425315.main :=
  ⟨fun _ _ _ =>
    ⟨fun X Y S => OMA.P_mo_425315.part_span_units X Y S,
     fun X Y Z W S₁ S₂ S₃ => OMA.P_mo_425315.part_span_assoc X Y Z W S₁ S₂ S₃⟩,
   fun _ _ =>
    ⟨fun A B M => OMA.P_mo_425315.part_coh_units A B M,
     fun A B C D M₁ M₂ M₃ => OMA.P_mo_425315.part_coh_assoc A B C D M₁ M₂ M₃,
     fun A B => OMA.P_mo_425315.part_coh_braid A B⟩⟩
