import OMAStatements.S_mo_341700

-- Problem: Derivation products belong to the cyclic 2-cocycle space W_K (MathOverflow 341700)
-- Upstream: statements/mo-341700.lean (OMA.S_mo_341700.main)
-- Credit: @yhay81

open OMA.S_mo_341700

theorem OMA.solution : type_of% @OMA.S_mo_341700.main := by
  intro k _ K _ _ u v
  constructor
  · intro a b c
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  · intro a b c
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
