import OMAStatements.S_mo_475699
import Mathlib

open OMA.S_mo_475699

theorem OMA.solution : type_of% @OMA.S_mo_475699.main := by
  constructor
  · intro R G A B C _ _ _ _ _ _ _ _ _ i p loc U V hexact hUV
    have hmem : ∀ g : G, g ∈ greenbergSel p loc ↔ loc g ∈ LinearMap.range i := by
      intro g
      simp only [greenbergSel, LinearMap.mem_ker, LinearMap.comp_apply]
      rw [← LinearMap.mem_ker, hexact]
    refine ⟨hmem, ?_, ?_, ?_⟩
    · intro g hg
      rw [hmem]
      rw [LinearMap.mem_ker.mp hg]
      exact (LinearMap.range i).zero_mem
    · exact Submodule.comap_mono hUV
    · ext b
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, rfl⟩, (hmem g).mp hg⟩
      · rintro ⟨⟨g, rfl⟩, hi⟩
        exact ⟨g, (hmem g).mpr hi, rfl⟩
  · intro K A B C _ _ _ _ _ _ _ _ i p hinj hsurj hexact
    have hrn : Module.finrank K (LinearMap.range p) + Module.finrank K (LinearMap.ker p) =
        Module.finrank K B :=
      LinearMap.finrank_range_add_finrank_ker p
    have hrp : Module.finrank K (LinearMap.range p) = Module.finrank K C := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    have hker : Module.finrank K (LinearMap.ker p) = Module.finrank K A := by
      rw [hexact, LinearMap.finrank_range_of_inj hinj]
    have hsum : Module.finrank K B = Module.finrank K A + Module.finrank K C := by
      omega
    exact ⟨hsum, fun h => by omega⟩
