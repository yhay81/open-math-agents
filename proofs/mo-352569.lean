import OMAStatements.S_mo_352569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352569.main := by
  intro G H I _ _ _ _ s t f r δ ⟨x, y, hxy⟩ hf hgap
  let u : G × H → ℝ := fun p => f p.1
  have hne : ∃ p q : G × H, u p ≠ u q := ⟨(x, 1), (y, 1), hxy⟩
  have heig : ∀ p : G × H, OMA.S_mo_352569.walk (fun i => (s i, t i)) u p = r * u p := by
    intro p
    simpa [OMA.S_mo_352569.walk, u] using hf p.1
  have h := hgap u r hne heig
  linarith
