import OMAStatements.S_mo_50570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50570.main := by
  intro G X _ _ _ _ _ D Q hD hDQ hopen
  constructor
  · intro hQ x
    have hne : (Set.range fun g : G => g • x).Nonempty := ⟨x, 1, one_smul G x⟩
    obtain ⟨_, ⟨g, rfl⟩, hq⟩ := hQ.inter_open_nonempty _ (hopen x) hne
    exact ⟨g, hq⟩
  · intro hhit
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    obtain ⟨g, hgx⟩ := hhit x
    have hWopen : IsOpen ((fun k : G => k • (g • x)) ⁻¹' U) :=
      hU.preimage (continuous_id.smul continuous_const)
    have hWne : ((fun k : G => k • (g • x)) ⁻¹' U).Nonempty :=
      ⟨g⁻¹, by simpa [inv_smul_smul] using hxU⟩
    obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty _ hWopen hWne
    exact ⟨d • (g • x), hdU, hDQ d hdD _ hgx⟩
