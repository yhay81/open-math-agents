import OMAStatements.S_mo_87548
import Mathlib

/-!
Proof of mo-87548. Mathlib's count of binary trees by number of internal nodes:
`BinaryTree.treesOfNumNodesEq_card_eq_catalan`.
-/

open OMA.S_mo_87548

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  intro n
  exact BinaryTree.treesOfNumNodesEq_card_eq_catalan n
