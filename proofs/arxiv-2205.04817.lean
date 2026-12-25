import OMAStatements.S_arxiv_2205_04817
import Mathlib

open OMA.S_arxiv_2205_04817

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04817.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g k s; unfold trisChi; omega
  · simp [trisChi]
  · intro n chiS h; unfold goodBridge; constructor <;> omega
  · simp [goodBridge]
  · intro n₁ n₂ χ₁ χ₂; unfold goodBridge; omega
  · intro g₁ g₂ p b
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold gluedGenus pageChi; omega
    · unfold gluedGenus; omega
    · unfold gluedGenus; omega
    · intro p' b' hp hb; unfold gluedGenus; omega
