import OMAStatements.S_mo_458564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, heI, f, hfJ, hef⟩ := Submodule.mem_sup.mp h1
  have hzero : I ⊓ J = ⊥ := hIJ.inf_eq_bot
  have hmem0 : ∀ x ∈ I, x * f = 0 := fun x hx => by
    have hI' : x * f ∈ I := by
      have : x * f = x - x * e := by
        have := congr_arg (x * ·) hef
        rw [mul_add, mul_one] at this; exact eq_sub_of_add_eq' this
      rw [this]; exact I.sub_mem hx (I.mul_mem_left x heI)
    have hJ' : x * f ∈ J := J.mul_mem_left x hfJ
    have hmem : x * f ∈ I ⊓ J := ⟨hI', hJ'⟩
    rwa [hzero] at hmem
  have hee : e * e = e := by
    have := hmem0 e heI
    have heq : e = e * (e + f) := by rw [hef, mul_one]
    rw [mul_add, this, add_zero] at heq
    exact heq.symm
  refine ⟨e, hee, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heI))⟩
  intro x hx
  have heq : x = x * e := by
    have h := hmem0 x hx
    have h1x : x = x * (e + f) := by rw [hef, mul_one]
    rw [mul_add, h, add_zero] at h1x
    exact h1x
  rw [heq]
  exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
