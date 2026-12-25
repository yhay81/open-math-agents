import OMAStatements.S_mo_495564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495564.main := by
  refine ⟨?_, ?_⟩
  · intro X0 X1 X2 d0 d1 s0 f0 f1 f2 hd0s hd1s h01 h02 h12
    refine ⟨?_, ?_⟩
    · intro hL f
      obtain ⟨σ, hσ2, hσ1⟩ := hL f (s0 (d1 f)) (by rw [hd1s])
      refine ⟨f0 σ, σ, ?_, ?_, hσ2, rfl, hσ1⟩
      · rw [← hσ2, ← h02]
      · rw [h01, hσ1, hd0s]
    · intro hR f
      obtain ⟨σ, hσ0, hσ1⟩ := hR f (s0 (d0 f)) (by rw [hd0s])
      refine ⟨f2 σ, σ, ?_, ?_, hσ0, rfl, hσ1⟩
      · rw [← h02, hσ0]
      · rw [← h12, hσ1, hd1s]
  · refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ hbc
      dsimp at hbc
      subst hbc
      exact ⟨⟨(a, b, d), hab, hcd⟩, rfl, rfl⟩
    · intro hL
      obtain ⟨σ, hσ2, hσ1⟩ := hL ⟨(0, 1), by decide⟩ ⟨(0, 0), le_rfl⟩ rfl
      have h1 : σ.1.2.1 = 1 := by
        have := congr_arg (fun p => p.1.2) hσ2
        exact this
      have h2 : σ.1.2.2 = 0 := by
        have := congr_arg (fun p => p.1.2) hσ1
        exact this
      have hle : σ.1.2.1 ≤ σ.1.2.2 := σ.2.2
      rw [h1, h2] at hle
      exact absurd hle (by decide)
    · intro hR
      obtain ⟨σ, hσ0, hσ1⟩ := hR ⟨(0, 1), by decide⟩ ⟨(1, 1), le_rfl⟩ rfl
      have h1 : σ.1.2.1 = 0 := by
        have := congr_arg (fun p => p.1.1) hσ0
        exact this
      have h2 : σ.1.1 = 1 := by
        have := congr_arg (fun p => p.1.1) hσ1
        exact this
      have hle : σ.1.1 ≤ σ.1.2.1 := σ.2.1
      rw [h1, h2] at hle
      exact absurd hle (by decide)
