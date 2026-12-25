import OMAStatements.S_mo_389391
import Mathlib

open OMA.S_mo_389391

theorem OMA.solution : type_of% @OMA.S_mo_389391.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W M _ _ _ σ Φ hsemi c eig Wfix
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change Φ 0 = c • 0
      rw [map_zero, smul_zero]
    · intro x hx y hy
      change Φ (x + y) = c • (x + y)
      rw [map_add, show Φ x = c • x from hx, show Φ y = c • y from hy, smul_add]
    · intro x hx
      change Φ (-x) = c • (-x)
      rw [map_neg, show Φ x = c • x from hx, smul_neg]
    · intro w hw z hz
      change Φ (w • z) = c • (w • z)
      rw [hsemi, show σ w = w from hw, show Φ z = c • z from hz, smul_comm]
    · intro w z hz hne hmem
      have h1 : Φ (w • z) = c • (w • z) := hmem
      rw [hsemi, show Φ z = c • z from hz, smul_smul, smul_smul] at h1
      apply hne
      rw [show c * (σ w - w) = σ w * c - c * w by ring, sub_smul, sub_eq_zero]
      exact h1
  · intro R M I _ _ _ S cof uni
    dsimp only [cof, uni]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ∀ᶠ v in Filter.cofinite, (0 : M) ∈ S v
      exact Filter.Eventually.of_forall fun v => (S v).zero_mem
    · intro x hx y hy
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, y ∈ S v at hy
      change ∀ᶠ v in Filter.cofinite, x + y ∈ S v
      filter_upwards [hx, hy] with v hvx hvy
      exact (S v).add_mem hvx hvy
    · intro x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, -x ∈ S v
      filter_upwards [hx] with v hv
      exact (S v).neg_mem hv
    · intro r x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, r • x ∈ S v
      filter_upwards [hx] with v hv
      exact (S v).smul_mem r hv
    · intro hinf x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      exact hx.exists
  · refine ⟨fun b => if b then Submodule.span ℤ {(0, 1)} else Submodule.span ℤ {(1, 0)},
      (1, 0), (0, 1), ?_, ?_, ?_⟩
    · exact Submodule.subset_span (Set.mem_singleton _)
    · exact Submodule.subset_span (Set.mem_singleton _)
    · rintro ⟨b, hb⟩
      cases b with
      | false =>
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hb
        have h2 := congr_arg Prod.snd hk
        simp at h2
      | true =>
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hb
        have h1 := congr_arg Prod.fst hk
        simp at h1
