import OMAStatements.S_mo_356142
import Mathlib

open OMA.S_mo_356142

namespace OMA.P_mo_356142

private def W_ex : ℕ → Type
  | 0 => ℤ
  | _ + 1 => PUnit

private instance instW_ex : ∀ i, AddCommGroup (W_ex i)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

private def stepW_ex : ∀ i, W_ex (i + 1) →+ W_ex i
  | 0 => 0
  | _ + 1 => 0

private def phi_ex : ∀ i, W_ex i →+ ℤ
  | 0 => AddMonoidHom.id ℤ
  | _ + 1 => 0

end OMA.P_mo_356142

theorem OMA.solution : type_of% @OMA.S_mo_356142.main := by
  refine ⟨?_, ?_⟩
  · intro W V _ _ K K' _ _ stepW augW stepV augV φ ψ hstep haug
    have hcomm : ∀ i, ψ.comp (toBase W stepW augW i) = (toBase V stepV augV i).comp (φ i) := by
      intro i
      induction i with
      | zero => exact haug
      | succ m ih =>
        ext x
        have h1 := DFunLike.congr_fun ih (stepW m x)
        have h2 := DFunLike.congr_fun (hstep m) x
        change ψ (toBase W stepW augW m (stepW m x)) =
          toBase V stepV augV m (stepV m (φ (m + 1) x))
        rw [show ψ (toBase W stepW augW m (stepW m x)) =
          toBase V stepV augV m (φ m (stepW m x)) from h1]
        rw [show φ m (stepW m x) = stepV m (φ (m + 1) x) from h2]
    have hdec : ∀ i, towerFil W stepW augW (i + 1) ≤ towerFil W stepW augW i := by
      rintro i _ ⟨x, rfl⟩
      exact ⟨stepW i x, rfl⟩
    have hmap_le : ∀ i, (towerFil W stepW augW i).map ψ ≤ towerFil V stepV augV i := by
      rintro i _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φ i x, (DFunLike.congr_fun (hcomm i) x).symm⟩
    have hmap_eq : (∀ i, Function.Surjective (φ i)) →
        ∀ i, (towerFil W stepW augW i).map ψ = towerFil V stepV augV i := by
      intro hsurj i
      apply le_antisymm (hmap_le i)
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj i y
      exact ⟨toBase W stepW augW i x, ⟨x, rfl⟩, DFunLike.congr_fun (hcomm i) x⟩
    refine ⟨hdec, hmap_le, hmap_eq, ?_⟩
    intro hsurj hbij i
    let eψ : K ≃+ K' := AddEquiv.ofBijective ψ hbij
    have heq_i : (towerFil W stepW augW i).map ψ = towerFil V stepV augV i := hmap_eq hsurj i
    have heq_succ : (towerFil W stepW augW (i + 1)).map ψ = towerFil V stepV augV (i + 1) :=
      hmap_eq hsurj (i + 1)
    let eSub : towerFil W stepW augW i ≃+ towerFil V stepV augV i :=
      { toFun := fun ⟨k, hk⟩ => ⟨ψ k, heq_i ▸ ⟨k, hk, rfl⟩⟩
        invFun := fun ⟨k', hk'⟩ =>
          ⟨eψ.symm k', by
            rw [← heq_i] at hk'
            obtain ⟨k, hk, rfl⟩ := hk'
            have : eψ.symm (ψ k) = k := eψ.symm_apply_apply k
            rwa [this]⟩
        left_inv := fun ⟨k, _⟩ => Subtype.ext (eψ.symm_apply_apply k)
        right_inv := fun ⟨k', _⟩ => Subtype.ext (eψ.apply_symm_apply k')
        map_add' := fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (map_add ψ a b) }
    have hsub_eq : ((towerFil W stepW augW (i + 1)).addSubgroupOf (towerFil W stepW augW i)).map
        eSub.toAddMonoidHom =
        (towerFil V stepV augV (i + 1)).addSubgroupOf (towerFil V stepV augV i) := by
      ext ⟨k', hk'⟩
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
      constructor
      · rintro ⟨⟨k, hk⟩, hsucc, hmap⟩
        have hkeq : ψ k = k' := congrArg Subtype.val hmap
        rw [← hkeq, ← heq_succ]
        exact ⟨k, hsucc, rfl⟩
      · intro hsucc'
        rw [← heq_succ] at hsucc'
        obtain ⟨k, hsucc, hkeq⟩ := hsucc'
        refine ⟨⟨k, hdec i hsucc⟩, hsucc, Subtype.ext hkeq⟩
    let SW := (towerFil W stepW augW (i + 1)).addSubgroupOf (towerFil W stepW augW i)
    let SV := (towerFil V stepV augV (i + 1)).addSubgroupOf (towerFil V stepV augV i)
    let fwd : (towerFil W stepW augW i ⧸ SW) →+ (towerFil V stepV augV i ⧸ SV) :=
      QuotientAddGroup.lift SW ((QuotientAddGroup.mk' SV).comp eSub.toAddMonoidHom)
        (fun x hx => by
          change QuotientAddGroup.mk (eSub x) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          change eSub x ∈ SV
          dsimp only [SV]
          rw [← hsub_eq]
          exact ⟨x, hx, rfl⟩)
    let bwd : (towerFil V stepV augV i ⧸ SV) →+ (towerFil W stepW augW i ⧸ SW) :=
      QuotientAddGroup.lift SV ((QuotientAddGroup.mk' SW).comp eSub.symm.toAddMonoidHom)
        (fun y hy => by
          change QuotientAddGroup.mk (eSub.symm y) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          change eSub.symm y ∈ SW
          dsimp only [SV] at hy
          rw [← hsub_eq] at hy
          obtain ⟨x, hx, hxy⟩ := hy
          have : eSub.symm y = x := by rw [← hxy]; exact eSub.symm_apply_apply x
          rwa [this])
    exact ⟨{
      toFun := fwd
      invFun := bwd
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change QuotientAddGroup.mk (eSub.symm (eSub x)) = QuotientAddGroup.mk x
        rw [eSub.symm_apply_apply]
      right_inv := fun q => by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        change QuotientAddGroup.mk (eSub (eSub.symm y)) = QuotientAddGroup.mk y
        rw [eSub.apply_symm_apply]
      map_add' := map_add fwd }⟩
  · refine ⟨OMA.P_mo_356142.W_ex, fun _ => ℤ, OMA.P_mo_356142.instW_ex, fun _ => inferInstance,
      OMA.P_mo_356142.stepW_ex, AddMonoidHom.id ℤ, fun _ => AddMonoidHom.id ℤ,
      AddMonoidHom.id ℤ, OMA.P_mo_356142.phi_ex, ?_, rfl, ?_⟩
    · intro i
      cases i with
      | zero => ext x; rfl
      | succ m => ext x; rfl
    · rw [lt_iff_le_and_ne]
      constructor
      · intro x _; exact ⟨x, rfl⟩
      · intro heq
        have h1 : (1 : ℤ) ∈ towerFil (fun _ => ℤ) (fun _ => AddMonoidHom.id ℤ)
            (AddMonoidHom.id ℤ) 1 := ⟨1, rfl⟩
        rw [← heq] at h1
        obtain ⟨u, hu⟩ := h1
        have hz : (0 : ℤ) = 1 := hu
        omega