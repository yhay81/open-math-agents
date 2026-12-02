import OMAStatements.S_mo_474509
import Mathlib

/-!
Proof of mo-474509. The Schröder–Bernstein theorem: Function.Embedding.schroeder_bernstein.
-/

open OMA.S_mo_474509

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
