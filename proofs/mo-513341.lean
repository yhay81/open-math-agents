import OMAStatements.S_mo_513341
import Mathlib

namespace OMA.P_mo_513341

open OMA.S_mo_513341

private lemma le0_shift_nat (T : TStruct) (k : ℕ) (X : T.Obj) (hX : T.le0 X) :
    T.le0 (T.shift k X) := by
  induction k with
  | zero =>
    simpa [T.shift_zero] using hX
  | succ m ih =>
    have h1 : T.le0 (T.shift 1 (T.shift m X)) := T.le0_shift_pos _ ih
    rw [T.shift_add] at h1
    have heq : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
    rwa [heq] at h1

private lemma genBy_shift (T : TStruct) (H : T.Obj → Prop) (k : ℤ) (X : T.Obj)
    (hX : GenBy T H X) : GenBy T H (T.shift k X) := by
  induction hX with
  | shift_mem j Y hY =>
    rw [T.shift_add]
    exact GenBy.shift_mem (k + j) Y hY
  | ext A B C hExt _ _ ihA ihC =>
    exact GenBy.ext _ _ _ (T.Ext_shift k A B C hExt) ihA ihC

private lemma part_genBy (T : TStruct) (S : T.Obj → Prop)
    (hshift : ∀ k X, S X → S (T.shift k X))
    (htrunc : ∀ X, S X → S (T.τLE X) ∧ S (T.τGE X))
    (n : ℕ) (a : ℤ) (X : T.Obj)
    (hSX : S X) (hge : T.ge0 (T.shift a X)) (hle : T.le0 (T.shift (a + n) X)) :
    GenBy T (fun Y => S Y ∧ Heart T Y) X := by
  induction n generalizing a X with
  | zero =>
    have hle' : T.le0 (T.shift a X) := by simpa using hle
    have hH : S (T.shift a X) ∧ Heart T (T.shift a X) := ⟨hshift a X hSX, hle', hge⟩
    have heq : T.shift (-a) (T.shift a X) = X := by
      rw [T.shift_add, neg_add_cancel, T.shift_zero]
    exact heq ▸ GenBy.shift_mem (-a) (T.shift a X) hH
  | succ m ih =>
    let Y := T.shift a X
    have hSY : S Y := hshift a X hSX
    have hExtY : T.Ext (T.τLE Y) Y (T.τGE Y) := T.trunc_ext Y
    have hSτ : S (T.τLE Y) ∧ S (T.τGE Y) := htrunc Y hSY
    -- Show `τLE Y` lies in the heart of `T`.
    have hτle_le : T.le0 (T.τLE Y) := T.trunc_le Y
    have hτge_neg1 : T.ge0 (T.shift (-1) (T.τGE Y)) := by
      have h1 : T.ge0 (T.shift (-1) (T.shift 1 (T.τGE Y))) :=
        T.ge0_shift_neg _ (T.trunc_ge Y)
      have h2 : T.ge0 (T.shift (-1) (T.shift (-1) (T.shift 1 (T.τGE Y)))) :=
        T.ge0_shift_neg _ h1
      rw [T.shift_add, T.shift_add] at h2
      have heq : (-1 : ℤ) + -1 + 1 = -1 := by omega
      rwa [heq] at h2
    have hτle_ge : T.ge0 (T.τLE Y) :=
      T.ge0_ext _ _ _ (T.Ext_rotL _ _ _ hExtY) hτge_neg1 hge
    have hGenLE : GenBy T (fun Z => S Z ∧ Heart T Z) (T.τLE Y) := by
      have h0 := GenBy.shift_mem (T := T) (H := fun Z => S Z ∧ Heart T Z)
        0 (T.τLE Y) ⟨hSτ.1, hτle_le, hτle_ge⟩
      rwa [T.shift_zero] at h0
    -- Show `τGE Y` lies in `[1, 1 + m]`.
    have hτge_ge : T.ge0 (T.shift 1 (T.τGE Y)) := T.trunc_ge Y
    have hY_le : T.le0 (T.shift ((m + 1 : ℕ) : ℤ) Y) := by
      dsimp only [Y]
      rw [T.shift_add]
      have heq : ((m + 1 : ℕ) : ℤ) + a = a + ((m + 1 : ℕ) : ℤ) := by omega
      rwa [heq]
    have hτle_pos : T.le0 (T.shift ((m + 1 : ℕ) : ℤ) (T.shift 1 (T.τLE Y))) := by
      have h1 := le0_shift_nat T (m + 1) (T.shift 1 (T.τLE Y)) (T.le0_shift_pos _ hτle_le)
      exact h1
    have hExtRot : T.Ext (T.shift ((m + 1 : ℕ) : ℤ) Y)
        (T.shift ((m + 1 : ℕ) : ℤ) (T.τGE Y))
        (T.shift ((m + 1 : ℕ) : ℤ) (T.shift 1 (T.τLE Y))) :=
      T.Ext_shift _ _ _ _ (T.Ext_rotR _ _ _ hExtY)
    have hτge_le : T.le0 (T.shift (1 + (m : ℤ)) (T.τGE Y)) := by
      have h1 := T.le0_ext _ _ _ hExtRot hY_le hτle_pos
      have heq : ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) := by omega
      rwa [heq] at h1
    have hGenGE : GenBy T (fun Z => S Z ∧ Heart T Z) (T.τGE Y) :=
      ih 1 (T.τGE Y) hSτ.2 hτge_ge hτge_le
    have hGenY : GenBy T (fun Z => S Z ∧ Heart T Z) Y :=
      GenBy.ext _ _ _ hExtY hGenLE hGenGE
    have hGenX := genBy_shift T _ (-a) Y hGenY
    dsimp only [Y] at hGenX
    rw [T.shift_add, neg_add_cancel, T.shift_zero] at hGenX
    exact hGenX

end OMA.P_mo_513341

theorem OMA.solution : type_of% @OMA.S_mo_513341.main := by
  constructor
  · intro T S hshift hext hret htrunc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X hX
      exact ⟨hshift 1 X hX.1, T.le0_shift_pos X hX.2⟩
    · intro X hX
      exact ⟨hshift (-1) X hX.1, T.ge0_shift_neg X hX.2⟩
    · intro A B C hExt hA hC
      exact ⟨hext A B C hExt hA.1 hC.1,
        T.le0_ext A B C hExt hA.2.1 hC.2.1,
        T.ge0_ext A B C hExt hA.2.2 hC.2.2⟩
    · intro A B hR hB
      exact ⟨hret A B hR hB.1,
        T.le0_retract A B hR hB.2.1,
        T.ge0_retract A B hR hB.2.2⟩
    · intro X hSX
      exact ⟨⟨(htrunc X hSX).1, T.trunc_le X⟩,
        ⟨(htrunc X hSX).2, T.trunc_ge X⟩,
        T.trunc_ext X⟩
    · intro n a X hSX hge hle
      exact OMA.P_mo_513341.part_genBy T S hshift htrunc n a X hSX hge hle
  · intro R _ _ M _ _ hM
    have : Module.Finite R M := hM
    refine ⟨?_, ?_, ?_⟩
    · intro N
      exact ⟨inferInstance, inferInstance⟩
    · intro N _ _ E _ _ f g _ hg hfg hN
      have : Module.Finite R N := hN
      have hker : Module.Finite R (LinearMap.ker g) := by
        rw [← hfg]
        exact Module.Finite.range f
      have hquot : Module.Finite R (E ⧸ LinearMap.ker g) :=
        Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective g hg).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
    · intro N _ _ i r hri
      have hsurj : Function.Surjective r := fun x => ⟨i x, by
        have := congrArg (fun φ => φ x) hri
        simpa using this⟩
      exact Module.Finite.of_surjective r hsurj
