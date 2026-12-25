import OMAStatements.S_mo_42693
import Mathlib

open CategoryTheory OMA.S_mo_42693

namespace OMA.P_mo_42693

private lemma prevDiff_val {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1))
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (c i : ℤ)
    (y : truncSub C d c (i - 1)) :
    (prevDiff (fun j => truncSub C d c j) (truncDiff C d hd c) i y).1 =
      prevDiff C d i y.1 := by
  have haux : ∀ (j : ℤ) (hj : j + 1 = i) (z : truncSub C d c j),
      (prevDiffAux (fun k => truncSub C d c k) hj (truncDiff C d hd c j) z).1 =
        prevDiffAux C hj (d j) z.1 := by
    intro j hj z; subst hj; rfl
  exact haux (i - 1) (sub_add_cancel i 1) y

private lemma mem_truncSub_of_lt {R : Type u} [CommRing R] (C : ℤ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i : ℤ, C i →ₗ[R] C (i + 1)) (c j : ℤ) (hj : j < c) (x : C j) :
    x ∈ truncSub C d c j := by
  simp [truncSub, hj]

end OMA.P_mo_42693

theorem OMA.solution : type_of% @OMA.S_mo_42693.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ C _ _ d hd c
    refine ⟨?_, ?_, ?_⟩
    · intro i
      apply LinearMap.ext; intro x
      apply Subtype.ext
      exact LinearMap.congr_fun (hd i) x.1
    · intro i hi
      let eKer : LinearMap.ker (truncDiff C d hd c i) ≃ₗ[R] LinearMap.ker (d i) :=
        { toFun := fun x => ⟨x.1.1, by
            have hx : truncDiff C d hd c i x.1 = 0 := x.2
            exact congrArg Subtype.val hx⟩
          invFun := fun y =>
            ⟨⟨y.1, by
                by_cases hlt : i < c
                · exact OMA.P_mo_42693.mem_truncSub_of_lt C d c i hlt y.1
                · have heq : i = c := by omega
                  simp [truncSub, heq, y.2]⟩,
             Subtype.ext y.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsub_map : (cohomSub (fun j => truncSub C d c j) (truncDiff C d hd c) i).map
          eKer.toLinearMap = cohomSub C d i := by
        ext ⟨z, hz⟩
        simp only [Submodule.mem_map, cohomSub, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range]
        constructor
        · rintro ⟨⟨⟨w, hw⟩, hkw⟩, ⟨y, hy⟩, hmap⟩
          have hzw : w = z := congrArg Subtype.val hmap
          refine ⟨y.1, ?_⟩
          calc prevDiff C d i y.1
              = (prevDiff (fun j => truncSub C d c j) (truncDiff C d hd c) i y).1 :=
                  (OMA.P_mo_42693.prevDiff_val C d hd c i y).symm
            _ = w := congrArg Subtype.val hy
            _ = z := hzw
        · rintro ⟨y, hy⟩
          have hlt : i - 1 < c := by omega
          let yt : truncSub C d c (i - 1) :=
            ⟨y, OMA.P_mo_42693.mem_truncSub_of_lt C d c (i - 1) hlt y⟩
          let zt : truncSub C d c i :=
            ⟨z, by
              by_cases hilt : i < c
              · exact OMA.P_mo_42693.mem_truncSub_of_lt C d c i hilt z
              · have heq : i = c := by omega
                simp [truncSub, heq, hz]⟩
          refine ⟨⟨zt, Subtype.ext hz⟩, ⟨yt, Subtype.ext ?_⟩, rfl⟩
          exact (OMA.P_mo_42693.prevDiff_val C d hd c i yt).trans hy
      exact ⟨Submodule.Quotient.equiv _ _ eKer hsub_map⟩
    · intro i hi
      constructor
      intro a b
      obtain ⟨⟨⟨x, hx⟩, _⟩, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨⟨⟨y, hy⟩, _⟩, rfl⟩ := Submodule.mkQ_surjective _ b
      simp only [truncSub, if_neg (by omega : ¬ i < c), if_neg (by omega : ¬ i = c),
        Submodule.mem_bot] at hx hy
      subst hx hy
      rfl
  · intro c d0 _ ⟨e⟩
    have hbot : truncSub (fun _ => ℤ) d0 c (c + 1) = ⊥ := by
      simp [truncSub, show ¬ (c + 1 < c) by omega, show ¬ (c + 1 = c) by omega]
    have hsub : Subsingleton (truncSub (fun _ => ℤ) d0 c (c + 1)) := by
      rw [hbot]; exact inferInstance
    have h0 : e.symm (1 : ℤ) = e.symm 0 := Subsingleton.elim _ _
    exact one_ne_zero (e.symm.injective h0)
  · intro 𝒞 _ c C C' α i hi X
    exact ⟨{
      toFun := fun f => f ≫ (α i hi).hom
      invFun := fun g => g ≫ (α i hi).inv
      left_inv := fun f => by simp
      right_inv := fun g => by simp }⟩