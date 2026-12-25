import OMAStatements.S_mo_144596
import Mathlib

open OMA.S_mo_144596

theorem OMA.solution : type_of% @OMA.S_mo_144596.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M f hf p hp hfp
    have hfix : f ((f p).1, 0) = ((f p).1, 0) := hf (f p).1
    have heq : f p = ((f p).1, 0) := Prod.ext rfl hfp
    have hp0 : p = ((f p).1, 0) := f.injective (heq.trans hfix.symm)
    exact hp (congrArg Prod.snd hp0)
  · intro n
    constructor
    · unfold igusaRange
      simp only [le_min_iff]
      omega
    · omega
  · unfold igusaRange
    decide
  · intro K
    refine ⟨3 * max K 0 + 13, ?_⟩
    unfold igusaRange
    omega
  · intro t
    exact ⟨by ring, by norm_num, by norm_num, fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
