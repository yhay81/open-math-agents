import OMAStatements.S_mo_479330

-- Problem: Uniqueness of the counit of an adjunction from its unit (MathOverflow 479330)
-- Upstream: statements/mo-479330.lean (OMA.S_mo_479330.main)
-- Credit: @yhay81

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C _ D _ F G adj₁ adj₂ hunit
  have heq : adj₁ = adj₂ := Adjunction.ext hunit
  exact ⟨congrArg Adjunction.counit heq, heq⟩
