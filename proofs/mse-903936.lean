import OMAStatements.S_mse_903936
import Mathlib

open OMA.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, ?_⟩
  · intro V prec dur deadline v lo hi hlo hhi hbd delay
    constructor
    · rintro ⟨s, hs, hsv⟩
      obtain ⟨hl, hr⟩ := hbd s hs
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hd0, hdh⟩
      by_cases heq : hi v = lo v
      · have hdelay0 : delay = 0 := by linarith
        exact ⟨lo, hlo, by linarith⟩
      · have hpos : 0 < hi v - lo v := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq).symm
        let θ : ℝ := delay / (hi v - lo v)
        have hθ0 : 0 ≤ θ := div_nonneg hd0 hpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr hdh
        let s : V → ℝ := fun u => (1 - θ) * lo u + θ * hi u
        refine ⟨s, ⟨?_, ?_⟩, ?_⟩
        · intro u
          have hl := hlo.1 u
          have hh := hhi.1 u
          exact ⟨by dsimp only [s]; nlinarith, by dsimp only [s]; nlinarith⟩
        · intro u w huw
          have hl := hlo.2 u w huw
          have hh := hhi.2 u w huw
          dsimp only [s]
          nlinarith
        · dsimp only [s, θ]
          field_simp [hpos.ne']
          ring
  · intro v hv
    fin_cases v <;> first | exact absurd rfl hv | decide
