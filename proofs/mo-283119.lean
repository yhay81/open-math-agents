import OMAStatements.S_mo_283119
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

open OMA.S_mo_283119

namespace OMA.P_mo_283119

theorem isCompact_right_parametrix
    {E_X F_X E_Z F_Z E_t F_t : Type}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
    [NormedAddCommGroup F_X] [NormedSpace ℝ F_X]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup F_Z] [NormedSpace ℝ F_Z]
    [NormedAddCommGroup E_t] [NormedSpace ℝ E_t]
    [NormedAddCommGroup F_t] [NormedSpace ℝ F_t]
    {L : E_X →L[ℝ] F_X} {L_Z : E_Z →L[ℝ] F_Z} {L_t : E_t →L[ℝ] F_t}
    (D : PatchingData L L_Z L_t)
    {P_Z : F_Z →L[ℝ] E_Z} {P_t : F_t →L[ℝ] E_t}
    (hRZ : IsCompactOperator (L_Z.comp P_Z - ContinuousLinearMap.id ℝ F_Z : F_Z → F_Z))
    (hRt : IsCompactOperator (L_t.comp P_t - ContinuousLinearMap.id ℝ F_t : F_t → F_t)) :
    IsCompactOperator
      (L.comp (D.η_Z.comp (P_Z.comp D.β_Z) + D.η_t.comp (P_t.comp D.β_t)) -
        ContinuousLinearMap.id ℝ F_X : F_X → F_X) := by
  have heq :
      (L.comp (D.η_Z.comp (P_Z.comp D.β_Z) + D.η_t.comp (P_t.comp D.β_t)) -
          ContinuousLinearMap.id ℝ F_X : F_X → F_X) =
        ((L.comp D.η_Z - D.η_Z'.comp L_Z : E_Z → F_X) ∘ (P_Z.comp D.β_Z)) +
        (D.η_Z' ∘ ((L_Z.comp P_Z - ContinuousLinearMap.id ℝ F_Z : F_Z → F_Z) ∘ D.β_Z)) +
        ((L.comp D.η_t - D.η_t'.comp L_t : E_t → F_X) ∘ (P_t.comp D.β_t)) +
        (D.η_t' ∘ ((L_t.comp P_t - ContinuousLinearMap.id ℝ F_t : F_t → F_t) ∘ D.β_t)) := by
    funext u
    have hpart := congr_arg (fun T : F_X →L[ℝ] F_X => T u) D.partition_F
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hpart
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, FunLike.coe_add, map_add, map_sub]
    calc L (D.η_Z (P_Z (D.β_Z u))) + L (D.η_t (P_t (D.β_t u))) - u
        = L (D.η_Z (P_Z (D.β_Z u))) + L (D.η_t (P_t (D.β_t u))) -
            (D.η_Z' (D.β_Z u) + D.η_t' (D.β_t u)) := by rw [hpart]
      _ = L (D.η_Z (P_Z (D.β_Z u))) - D.η_Z' (L_Z (P_Z (D.β_Z u))) +
            (D.η_Z' (L_Z (P_Z (D.β_Z u))) - D.η_Z' (D.β_Z u)) +
            (L (D.η_t (P_t (D.β_t u))) - D.η_t' (L_t (P_t (D.β_t u)))) +
            (D.η_t' (L_t (P_t (D.β_t u))) - D.η_t' (D.β_t u)) := by abel
  rw [heq]
  have h1 : IsCompactOperator ((L.comp D.η_Z - D.η_Z'.comp L_Z : E_Z → F_X) ∘ (P_Z.comp D.β_Z)) :=
    D.comm_right_Z.comp_clm (P_Z.comp D.β_Z)
  have h2 : IsCompactOperator
      (D.η_Z' ∘ ((L_Z.comp P_Z - ContinuousLinearMap.id ℝ F_Z : F_Z → F_Z) ∘ D.β_Z)) :=
    (hRZ.comp_clm D.β_Z).clm_comp D.η_Z'
  have h3 : IsCompactOperator ((L.comp D.η_t - D.η_t'.comp L_t : E_t → F_X) ∘ (P_t.comp D.β_t)) :=
    D.comm_right_t.comp_clm (P_t.comp D.β_t)
  have h4 : IsCompactOperator
      (D.η_t' ∘ ((L_t.comp P_t - ContinuousLinearMap.id ℝ F_t : F_t → F_t) ∘ D.β_t)) :=
    (hRt.comp_clm D.β_t).clm_comp D.η_t'
  exact ((h1.add h2).add h3).add h4

theorem isCompact_left_parametrix
    {E_X F_X E_Z F_Z E_t F_t : Type}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
    [NormedAddCommGroup F_X] [NormedSpace ℝ F_X]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup F_Z] [NormedSpace ℝ F_Z]
    [NormedAddCommGroup E_t] [NormedSpace ℝ E_t]
    [NormedAddCommGroup F_t] [NormedSpace ℝ F_t]
    {L : E_X →L[ℝ] F_X} {L_Z : E_Z →L[ℝ] F_Z} {L_t : E_t →L[ℝ] F_t}
    (D : PatchingData L L_Z L_t)
    {P_Z : F_Z →L[ℝ] E_Z} {P_t : F_t →L[ℝ] E_t}
    (hLZ : IsCompactOperator (P_Z.comp L_Z - ContinuousLinearMap.id ℝ E_Z : E_Z → E_Z))
    (hLt : IsCompactOperator (P_t.comp L_t - ContinuousLinearMap.id ℝ E_t : E_t → E_t)) :
    IsCompactOperator
      ((D.η_Z.comp (P_Z.comp D.β_Z) + D.η_t.comp (P_t.comp D.β_t)).comp L -
        ContinuousLinearMap.id ℝ E_X : E_X → E_X) := by
  have heq :
      ((D.η_Z.comp (P_Z.comp D.β_Z) + D.η_t.comp (P_t.comp D.β_t)).comp L -
          ContinuousLinearMap.id ℝ E_X : E_X → E_X) =
        ((D.η_Z.comp P_Z) ∘ (D.β_Z.comp L - L_Z.comp D.β_Z' : E_X → F_Z)) +
        (D.η_Z ∘ ((P_Z.comp L_Z - ContinuousLinearMap.id ℝ E_Z : E_Z → E_Z) ∘ D.β_Z')) +
        ((D.η_t.comp P_t) ∘ (D.β_t.comp L - L_t.comp D.β_t' : E_X → F_t)) +
        (D.η_t ∘ ((P_t.comp L_t - ContinuousLinearMap.id ℝ E_t : E_t → E_t) ∘ D.β_t')) := by
    funext u
    have hpart := congr_arg (fun T : E_X →L[ℝ] E_X => T u) D.partition_E
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hpart
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, FunLike.coe_add, map_sub]
    calc D.η_Z (P_Z (D.β_Z (L u))) + D.η_t (P_t (D.β_t (L u))) - u
        = D.η_Z (P_Z (D.β_Z (L u))) + D.η_t (P_t (D.β_t (L u))) -
            (D.η_Z (D.β_Z' u) + D.η_t (D.β_t' u)) := by rw [hpart]
      _ = D.η_Z (P_Z (D.β_Z (L u))) - D.η_Z (P_Z (L_Z (D.β_Z' u))) +
            (D.η_Z (P_Z (L_Z (D.β_Z' u))) - D.η_Z (D.β_Z' u)) +
            (D.η_t (P_t (D.β_t (L u))) - D.η_t (P_t (L_t (D.β_t' u)))) +
            (D.η_t (P_t (L_t (D.β_t' u))) - D.η_t (D.β_t' u)) := by abel
  rw [heq]
  have h1 : IsCompactOperator
      ((D.η_Z.comp P_Z) ∘ (D.β_Z.comp L - L_Z.comp D.β_Z' : E_X → F_Z)) :=
    D.comm_left_Z.clm_comp (D.η_Z.comp P_Z)
  have h2 : IsCompactOperator
      (D.η_Z ∘ ((P_Z.comp L_Z - ContinuousLinearMap.id ℝ E_Z : E_Z → E_Z) ∘ D.β_Z')) :=
    (hLZ.comp_clm D.β_Z').clm_comp D.η_Z
  have h3 : IsCompactOperator
      ((D.η_t.comp P_t) ∘ (D.β_t.comp L - L_t.comp D.β_t' : E_X → F_t)) :=
    D.comm_left_t.clm_comp (D.η_t.comp P_t)
  have h4 : IsCompactOperator
      (D.η_t ∘ ((P_t.comp L_t - ContinuousLinearMap.id ℝ E_t : E_t → E_t) ∘ D.β_t')) :=
    (hLt.comp_clm D.β_t').clm_comp D.η_t
  exact ((h1.add h2).add h3).add h4

theorem finiteDimensional_ker_of_left_parametrix
    {E_X F_X : Type}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
    [NormedAddCommGroup F_X] [NormedSpace ℝ F_X]
    {L : E_X →L[ℝ] F_X} {P : F_X →L[ℝ] E_X}
    (hL : IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E_X : E_X → E_X)) :
    FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
  let K : Submodule ℝ E_X := LinearMap.ker L.toLinearMap
  have hK_closed : IsClosed (K : Set E_X) :=
    isClosed_singleton.preimage L.continuous
  have hcomp : IsCompactOperator (-(P.comp L - ContinuousLinearMap.id ℝ E_X : E_X → E_X) ∘
      K.subtypeL) :=
    hL.neg.comp_clm K.subtypeL
  have hEq : (-(P.comp L - ContinuousLinearMap.id ℝ E_X : E_X → E_X) ∘ K.subtypeL) =
      Subtype.val := by
    funext ⟨x, hx⟩
    have hLx : L x = 0 := hx
    simp [hLx]
  rw [hEq] at hcomp
  have hid : IsCompactOperator (id : K → K) :=
    hcomp.codRestrict (fun x => x.2) hK_closed
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ) hid

end OMA.P_mo_283119

theorem OMA.solution : type_of% @OMA.S_mo_283119.main := by
  intro E_X F_X E_Z F_Z E_t F_t _ _ _ _ _ _ _ _ _ _ _ _ L L_Z L_t D hZ ht
  rcases hZ with ⟨P_Z, hRZ, hLZ⟩
  rcases ht with ⟨P_t, hRt, hLt⟩
  let P : F_X →L[ℝ] E_X := D.η_Z.comp (P_Z.comp D.β_Z) + D.η_t.comp (P_t.comp D.β_t)
  have hR := OMA.P_mo_283119.isCompact_right_parametrix D hRZ hRt
  have hL := OMA.P_mo_283119.isCompact_left_parametrix D hLZ hLt
  exact ⟨⟨P, hR, hL⟩, OMA.P_mo_283119.finiteDimensional_ker_of_left_parametrix hL⟩
