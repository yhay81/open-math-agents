import OMAStatements.S_mo_130144
import Mathlib

open OMA.S_mo_130144

theorem OMA.solution : type_of% @OMA.S_mo_130144.main := by
  intro k K L ι _ _ _ _ _ _ _ v D hfin
  have hsec_sub : ∀ m : ℕ, (sections k v D m : Set L) ⊆ (sections K v D m : Set L) := by
    intro m f hf i hi
    exact hf i fun a => by
      rw [IsScalarTower.algebraMap_apply k K L]
      exact hi (algebraMap k K a)
  have himg_sub : ∀ m : ℕ,
      (imageField k (sections k v D m) : Set L) ⊆ (imageField K (sections K v D m) : Set L) := by
    intro m
    let F := imageField K (sections K v D m)
    let Fk : IntermediateField k L :=
      { carrier := F.carrier
        mul_mem' := F.mul_mem'
        add_mem' := F.add_mem'
        inv_mem' := F.inv_mem'
        algebraMap_mem' := fun a => by
          rw [IsScalarTower.algebraMap_apply k K L]
          exact F.algebraMap_mem (algebraMap k K a) }
    have hle : imageField k (sections k v D m) ≤ Fk := by
      unfold imageField
      rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨s, hs, t, ht, ht0, rfl⟩
      exact IntermediateField.subset_adjoin K
        {x | ∃ s ∈ sections K v D m, ∃ t ∈ sections K v D m, t ≠ 0 ∧ x = s / t}
        ⟨s, hsec_sub m hs, t, hsec_sub m ht, ht0, rfl⟩
    exact fun x hx => hle hx
  have hpart1 : ∀ m : ℕ,
      imageDim k (sections k v D m) ≤ Algebra.trdeg k K + imageDim K (sections K v D m) := by
    intro m
    let E := imageField k (sections k v D m)
    let F := imageField K (sections K v D m)
    let ιEF : E →ₐ[k] F :=
      { toFun := fun x => ⟨x.1, himg_sub m x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun a => Subtype.ext (by
          change (algebraMap k E a : L) = (algebraMap k F a : L)
          rw [IsScalarTower.algebraMap_apply k K F]
          exact IsScalarTower.algebraMap_apply k K L a) }
    have hinj : Function.Injective ιEF := fun _ _ h =>
      Subtype.ext (congrArg (fun z : F => z.1) h)
    have hle : Algebra.trdeg k E ≤ Algebra.trdeg k F := trdeg_le_of_injective ιEF hinj
    have hadd : Algebra.trdeg k K + Algebra.trdeg K F = Algebra.trdeg k F :=
      trdeg_add_eq (A := F) k K
    simpa [imageDim, E, F, hadd] using hle
  have hpart2 : GeneralType k v D → GeneralType K v D := by
    rintro ⟨m, hm, hne, hdim⟩
    refine ⟨m, hm, ?_, ?_⟩
    · intro hbot
      apply hne
      rw [Submodule.eq_bot_iff] at hbot ⊢
      intro f hf
      have hfK : f ∈ sections K v D m := hsec_sub m hf
      exact hbot f hfK
    · let F := imageField K (sections K v D m)
      have hle_FL : Algebra.trdeg K F ≤ Algebra.trdeg K L :=
        trdeg_le_of_injective F.val Subtype.val_injective
      have haddL : Algebra.trdeg k K + Algebra.trdeg K L = Algebra.trdeg k L :=
        trdeg_add_eq (A := L) k K
      have hge : Algebra.trdeg k L ≤ Algebra.trdeg k K + Algebra.trdeg K F := by
        calc Algebra.trdeg k L = imageDim k (sections k v D m) := hdim.symm
          _ ≤ Algebra.trdeg k K + imageDim K (sections K v D m) := hpart1 m
          _ = Algebra.trdeg k K + Algebra.trdeg K F := rfl
      have hk_lt : Algebra.trdeg k K < Cardinal.aleph0 := by
        refine lt_of_le_of_lt ?_ hfin
        rw [← haddL]
        exact le_add_right le_rfl
      have hKL_lt : Algebra.trdeg K L < Cardinal.aleph0 := by
        refine lt_of_le_of_lt ?_ hfin
        rw [← haddL]
        exact le_add_left le_rfl
      have hKF_lt : Algebra.trdeg K F < Cardinal.aleph0 := lt_of_le_of_lt hle_FL hKL_lt
      obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hk_lt
      obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hKL_lt
      obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.mp hKF_lt
      have hab : a + b ≤ a + c := by
        have : (a : Cardinal) + (b : Cardinal) ≤ (a : Cardinal) + (c : Cardinal) := by
          rw [← ha, ← hb, ← hc, haddL]
          exact hge
        exact_mod_cast this
      have hcb : c ≤ b := by
        have : (c : Cardinal) ≤ (b : Cardinal) := by
          rw [← hc, ← hb]
          exact hle_FL
        exact_mod_cast this
      have heq : c = b := by omega
      change Algebra.trdeg K F = Algebra.trdeg K L
      rw [hc, hb, heq]
  have hpart3 : ∀ m : ℕ,
      imageField k (sections k v D m) = ⊤ → imageField K (sections K v D m) = ⊤ := by
    intro m htop
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    exact himg_sub m (by rw [htop]; trivial)
  exact ⟨hpart1, hpart2, hpart3⟩
