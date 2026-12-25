import OMAStatements.S_mo_42083
import Mathlib

namespace OMA.P_mo_42083

open OMA.S_mo_42083

end OMA.P_mo_42083

open OMA.P_mo_42083 OMA.S_mo_42083 in
theorem OMA.solution : type_of% @OMA.S_mo_42083.main := by
  intro w r h hne K V V' _ _ _ _ _ N F p q w₁ w₂ f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hsym
    set m := hodgeConiveau h hne
    have hm_mem : m ∈ h.support := Finset.min'_mem h.support hne
    have hm_nz : h m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
    have hwm_nz : h (w - m) ≠ 0 := by rwa [← hsym m]
    have hwm_mem : w - m ∈ h.support := Finsupp.mem_support_iff.mpr hwm_nz
    have hle : m ≤ w - m := Finset.min'_le h.support (w - m) hwm_mem
    refine ⟨by omega, by unfold hodgeLevel; omega, ?_⟩
    intro t ht
    refine ⟨Finset.min'_le h.support t ht, ?_⟩
    have hwt_nz : h (w - t) ≠ 0 := by rw [← hsym t]; exact Finsupp.mem_support_iff.mp ht
    have hwt_mem : w - t ∈ h.support := Finsupp.mem_support_iff.mpr hwt_nz
    have hle_t : m ≤ w - t := Finset.min'_le h.support (w - t) hwt_mem
    omega
  · unfold hodgeConiveau shiftHodge
    have hsup : (h.mapDomain (· + r)).support = h.support.image (· + r) := by
      ext t
      simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro ht
        have := Finsupp.mapDomain_apply (add_left_injective r) h (t - r)
        have ht_eq : (t - r) + r = t := by omega
        rw [ht_eq] at this
        refine ⟨t - r, ?_, ht_eq⟩
        rwa [← this]
      · rintro ⟨a, ha, rfl⟩
        rw [Finsupp.mapDomain_apply (add_left_injective r) h a]
        exact ha
    apply le_antisymm
    · have hm : h.support.min' hne + r ∈ (h.mapDomain (· + r)).support := by
        rw [hsup]; exact Finset.mem_image_of_mem _ (Finset.min'_mem h.support hne)
      exact Finset.min'_le _ _ hm
    · have hne' : (h.mapDomain (· + r)).support.Nonempty := by
        rcases hne with ⟨t, ht⟩
        exact ⟨t + r, (Finset.ext_iff.mp hsup (t + r)).mpr (Finset.mem_image_of_mem _ ht)⟩
      have hm := (Finset.ext_iff.mp hsup ((h.mapDomain (· + r)).support.min' hne')).mp
        (Finset.min'_mem _ hne')
      rcases Finset.mem_image.mp hm with ⟨a, ha, haeq⟩
      have := Finset.min'_le h.support a ha
      omega
  · intro hNF hdec hqp
    exact inf_eq_left.mpr (le_trans (hNF p) (hdec q p hqp))
  · intro hlt hpf
    have h := hpf w₁
    simp only [lt_irrefl, ite_false, hlt, ite_true, le_bot_iff] at h
    ext v
    have hv : f v ∈ Submodule.map f ⊤ := ⟨v, trivial, rfl⟩
    rw [h] at hv
    exact hv
  · simp [Finsupp.single_apply]
