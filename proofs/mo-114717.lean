import OMAStatements.S_mo_114717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  intro E F _ _ _ _ _ h hs
  set K := (LinearMap.ker h)ᗮ with hK
  have hc : IsCompl (LinearMap.ker h) K := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
  have hb : Function.Bijective (h.domRestrict K) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have h0 : h (a - b) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 hab
      have hm : a - b ∈ K := K.sub_mem ha hb
      have := (Submodule.disjoint_def.1 hc.disjoint) _ (LinearMap.mem_ker.2 h0) hm
      exact Subtype.ext (sub_eq_zero.1 this)
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      have hx : x ∈ LinearMap.ker h ⊔ K := by rw [hc.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨⟨b, hb⟩, ?_⟩
      simp [LinearMap.mem_ker.1 ha]
  refine ⟨hc, hb, ?_⟩
  let e := LinearEquiv.ofBijective (h.domRestrict K) hb
  refine ⟨K.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    exact e.apply_symm_apply y
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
