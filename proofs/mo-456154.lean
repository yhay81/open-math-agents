import OMAStatements.S_mo_456154
import Mathlib

open OMA.S_mo_456154

theorem OMA.solution : type_of% @OMA.S_mo_456154.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ W _ ρ L hstab
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g x y
      dsimp [affAct]
      rw [show ρ g.1 x + g.2.1 - (ρ g.1 y + g.2.1) = ρ g.1 (x - y) by
        rw [map_sub]; abel]
      exact (ρ g.1).norm_map (x - y)
    · intro w₁ w₂ t₁ t₂ x
      dsimp [affAct]
      rw [map_mul, map_add]
      change ρ w₁ (ρ w₂ x) + (t₁.1 + ρ w₁ t₂.1) = ρ w₁ (ρ w₂ x) + ρ w₁ t₂.1 + t₁.1
      abel
    · intro hρ ⟨w₁, t₁⟩ ⟨w₂, t₂⟩ heq
      have ht : t₁ = t₂ := by
        apply Subtype.ext
        have h0 := heq 0
        simpa [affAct] using h0
      subst ht
      have hw : w₁ = w₂ := by
        apply hρ
        apply LinearIsometryEquiv.ext; intro x
        have hx := heq x
        dsimp [affAct] at hx
        exact add_right_cancel hx
      subst hw
      rfl
    · intro w r x hx
      rw [(ρ w).norm_map x, hx]
    · rintro ⟨t₀, ht₀⟩
      have hinj : Function.Injective (fun n : ℤ => ((1 : W), n • t₀)) := by
        intro a b hab
        have hsub : (a • t₀).1 = (b • t₀).1 := congrArg (fun p : W × L => p.2.1) hab
        change a • t₀.1 = b • t₀.1 at hsub
        have hcast : (a : ℝ) • t₀.1 = (b : ℝ) • t₀.1 := by
          rw [Int.cast_smul_eq_zsmul ℝ a t₀.1, Int.cast_smul_eq_zsmul ℝ b t₀.1]
          exact hsub
        have hz : ((a : ℝ) - (b : ℝ)) • t₀.1 = 0 := by
          rw [sub_smul, hcast, sub_self]
        have hr : (a : ℝ) - (b : ℝ) = 0 := (smul_eq_zero.mp hz).resolve_right ht₀
        exact_mod_cast sub_eq_zero.mp hr
      exact Infinite.of_injective _ hinj
  · refine ⟨fun x => by dsimp [s1]; ring,
      fun x => by dsimp [s0]; ring,
      fun x y => by dsimp [s1]; rw [show -x - -y = -(x - y) by ring, abs_neg],
      fun x y => by dsimp [s0]; rw [show 2 - x - (2 - y) = -(x - y) by ring, abs_neg],
      fun x => by dsimp [s0, s1]; ring,
      ?_, ?_, ?_⟩
    · intro k₁ k₂ h
      have h0 : (0 : ℝ) + 2 * (k₁ : ℝ) = 0 + 2 * (k₂ : ℝ) := congrFun h 0
      have : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact_mod_cast this
    · rintro ⟨x, h1, h0⟩
      dsimp [s1, s0] at h1 h0
      linarith
    · intro x
      let k : ℤ := ⌊x / 2⌋
      have hk1 : (k : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
      have hk2 : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
      by_cases hmid : x - 2 * (k : ℝ) ≤ 1
      · exact ⟨k, Or.inl ⟨by linarith, hmid⟩⟩
      · exact ⟨k + 1, Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩