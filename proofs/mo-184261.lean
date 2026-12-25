import OMAStatements.S_mo_184261
import Mathlib

open OMA.S_mo_184261 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_184261.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Left adjoint preserves initial objects
    intro C D _ _ L R adj I hI Z
    obtain ⟨f, _, huniq⟩ := hI (R.obj Z)
    refine ⟨(adj.homEquiv I Z).symm f, trivial, fun g _ => ?_⟩
    have hg : adj.homEquiv I Z g = f := huniq (adj.homEquiv I Z g) trivial
    exact (adj.homEquiv I Z).injective (hg.trans ((adj.homEquiv I Z).apply_symm_apply f).symm)
  · -- (2) Left adjoint preserves binary coproducts
    intro C D _ _ L R adj X Y P i₁ i₂ hP Z a b
    obtain ⟨k, ⟨hk₁, hk₂⟩, huniq⟩ := hP (R.obj Z) (adj.homEquiv X Z a) (adj.homEquiv Y Z b)
    refine ⟨(adj.homEquiv P Z).symm k, ⟨?_, ?_⟩, ?_⟩
    · apply (adj.homEquiv X Z).injective
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hk₁]
    · apply (adj.homEquiv Y Z).injective
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hk₂]
    · rintro h ⟨h₁, h₂⟩
      have heq : adj.homEquiv P Z h = k := huniq (adj.homEquiv P Z h) ⟨by
        rw [← Adjunction.homEquiv_naturality_left, h₁], by
        rw [← Adjunction.homEquiv_naturality_left, h₂]⟩
      exact (adj.homEquiv P Z).injective (heq.trans ((adj.homEquiv P Z).apply_symm_apply k).symm)
  · -- (3) Left adjoint preserves pushouts
    intro C D _ _ L R adj W X Y P f g i₁ i₂ hcomm hP
    refine ⟨by rw [← L.map_comp, hcomm, L.map_comp], fun Z a b hab => ?_⟩
    have hab' : f ≫ adj.homEquiv X Z a = g ≫ adj.homEquiv Y Z b := by
      rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, hab]
    obtain ⟨k, ⟨hk₁, hk₂⟩, huniq⟩ := hP (R.obj Z) (adj.homEquiv X Z a) (adj.homEquiv Y Z b) hab'
    refine ⟨(adj.homEquiv P Z).symm k, ⟨?_, ?_⟩, ?_⟩
    · apply (adj.homEquiv X Z).injective
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hk₁]
    · apply (adj.homEquiv Y Z).injective
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hk₂]
    · rintro h ⟨h₁, h₂⟩
      have heq : adj.homEquiv P Z h = k := huniq (adj.homEquiv P Z h) ⟨by
        rw [← Adjunction.homEquiv_naturality_left, h₁], by
        rw [← Adjunction.homEquiv_naturality_left, h₂]⟩
      exact (adj.homEquiv P Z).injective (heq.trans ((adj.homEquiv P Z).apply_symm_apply k).symm)
  · -- (4) Fully faithful right adjoint has iso counit
    intro C D _ _ L R adj hff Z
    let v : Z ⟶ L.obj (R.obj Z) := hff.preimage (adj.unit.app (R.obj Z))
    have hRv : R.map v = adj.unit.app (R.obj Z) := hff.map_preimage _
    refine ⟨⟨v, ?_, ?_⟩⟩
    · apply (adj.homEquiv (R.obj Z) (L.obj (R.obj Z))).injective
      rw [Adjunction.homEquiv_naturality_right, hRv, Adjunction.homEquiv_unit,
          Adjunction.homEquiv_unit, adj.right_triangle_components, Category.id_comp]
      exact (Category.comp_id _).symm.trans
        (congrArg (adj.unit.app (R.obj Z) ≫ ·) (R.map_id (L.obj (R.obj Z))).symm)
    · apply hff.map_injective
      rw [R.map_comp, hRv, R.map_id, adj.right_triangle_components]
      rfl
