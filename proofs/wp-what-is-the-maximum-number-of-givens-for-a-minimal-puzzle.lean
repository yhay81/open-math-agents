import OMAStatements.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle
import Mathlib

open OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle

private def myGivens : List Clue := [
  (10, 0), (11, 1), (13, 2), (14, 3), (15, 4), (16, 5), (17, 6), (19, 2), 
  (20, 3), (21, 4), (23, 5), (24, 0), (25, 7), (26, 1), (29, 0), (31, 4), 
  (32, 7), (33, 1), (35, 5), (38, 7), (39, 5), (44, 0), (46, 1), (50, 6), 
  (52, 4), (56, 2), (57, 6), (59, 4), (61, 1), (62, 7), (64, 7), (67, 5), 
  (69, 6), (72, 1), (74, 6), (76, 7), (77, 2), (78, 5), (79, 0), (80, 4)
]

private def mainSolL : List Nat := [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]

private def altSolsL : List (Nat × Nat × List Nat) := [
  (10, 0, [4, 0, 5, 7, 6, 1, 2, 3, 8, 7, 8, 1, 0, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 3, 0, 6, 7, 4, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 8, 7, 4, 1, 5, 0, 6, 2, 3, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (11, 1, [4, 5, 1, 7, 6, 0, 2, 3, 8, 7, 0, 8, 1, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 8, 1, 5, 0, 3, 6, 7, 4, 2, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 8, 5, 1, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (13, 2, [5, 6, 4, 7, 0, 1, 2, 8, 3, 7, 0, 1, 2, 8, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 3, 2, 0, 3, 1, 5, 0, 2, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (14, 3, [5, 6, 4, 7, 0, 1, 3, 2, 8, 7, 0, 1, 3, 2, 8, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 3, 2, 8, 0, 2, 1, 5, 0, 8, 6, 7, 4, 3, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (15, 4, [7, 6, 5, 0, 1, 8, 4, 3, 2, 4, 0, 1, 7, 2, 3, 8, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 6, 4, 7, 5, 3, 1, 2, 8, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 2, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (16, 5, [7, 6, 4, 0, 1, 8, 2, 5, 3, 5, 0, 1, 7, 2, 3, 4, 8, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 3, 2, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (17, 6, [7, 4, 5, 0, 1, 8, 2, 3, 6, 6, 0, 1, 7, 2, 3, 4, 5, 8, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 8, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (19, 2, [7, 4, 5, 1, 6, 0, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 2, 6, 3, 4, 8, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 4, 2, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 8, 5, 1, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (20, 3, [5, 6, 4, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 3, 2, 8, 4, 6, 5, 0, 7, 1, 8, 3, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 2, 3, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 5, 2, 6, 8, 4, 3, 1, 7, 4, 7, 3, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (21, 4, [7, 6, 5, 4, 1, 0, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 4, 2, 3, 8, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (23, 5, [7, 6, 4, 0, 1, 5, 2, 8, 3, 8, 0, 1, 7, 2, 3, 4, 5, 6, 5, 2, 3, 4, 6, 8, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 3, 2, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (24, 0, [5, 4, 8, 7, 6, 1, 0, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 6, 2, 3, 4, 0, 5, 8, 7, 1, 8, 3, 0, 2, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 2, 3, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (25, 7, [5, 6, 4, 0, 1, 8, 3, 7, 2, 8, 0, 1, 7, 2, 3, 4, 5, 6, 7, 2, 3, 4, 6, 5, 0, 8, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 2, 3, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 2, 3, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (26, 1, [4, 5, 8, 7, 6, 0, 2, 3, 1, 7, 0, 1, 8, 2, 3, 4, 5, 6, 6, 2, 3, 4, 1, 5, 0, 7, 8, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 8, 1, 5, 0, 3, 6, 7, 4, 2, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (29, 0, [5, 6, 4, 7, 1, 0, 2, 8, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 8, 0, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 3, 2, 0, 0, 1, 5, 2, 3, 6, 7, 4, 8, 3, 5, 2, 6, 0, 4, 8, 1, 7, 4, 7, 0, 1, 5, 8, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (31, 4, [6, 4, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 4, 3, 0, 2, 8, 7, 1, 6, 5, 2, 6, 7, 5, 4, 1, 3, 8, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (32, 7, [4, 6, 5, 0, 1, 7, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 7, 4, 8, 1, 6, 5, 6, 4, 7, 5, 3, 1, 8, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (33, 1, [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 1, 4, 7, 8, 6, 5, 6, 4, 7, 5, 3, 8, 1, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 0, 5, 1, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (35, 5, [4, 6, 5, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 5, 3, 0, 2, 4, 7, 1, 6, 8, 6, 4, 7, 5, 1, 8, 2, 3, 0, 2, 1, 8, 0, 3, 6, 7, 4, 5, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (38, 7, [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 8, 5, 3, 1, 7, 6, 0, 5, 1, 7, 0, 8, 6, 3, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (39, 5, [4, 6, 5, 7, 1, 0, 8, 3, 2, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 5, 4, 7, 1, 3, 8, 2, 6, 0, 2, 1, 8, 5, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 0, 5, 1, 6, 2, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (44, 0, [7, 4, 5, 0, 6, 1, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 0, 3, 8, 2, 5, 1, 8, 2, 3, 6, 7, 4, 0, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (46, 1, [7, 4, 5, 1, 6, 0, 3, 2, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 4, 1, 7, 5, 3, 8, 2, 6, 0, 2, 5, 8, 0, 1, 6, 7, 4, 3, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 8, 5, 1, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (50, 6, [7, 4, 5, 0, 1, 6, 3, 2, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 2, 8, 0, 5, 1, 8, 2, 6, 0, 7, 4, 3, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (52, 4, [7, 4, 5, 0, 6, 1, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 2, 6, 7, 5, 1, 8, 3, 4, 0, 5, 1, 4, 3, 0, 6, 7, 8, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 2, 3, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (56, 2, [6, 5, 4, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 0, 3, 5, 6, 8, 4, 2, 1, 7, 4, 7, 2, 1, 5, 0, 6, 3, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (57, 6, [7, 4, 5, 6, 1, 0, 3, 2, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 2, 8, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 3, 5, 2, 0, 6, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (59, 4, [7, 5, 4, 0, 6, 1, 2, 8, 3, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 3, 2, 0, 3, 1, 5, 2, 0, 6, 7, 4, 8, 5, 4, 2, 6, 3, 0, 8, 1, 7, 0, 7, 8, 1, 5, 4, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (61, 1, [7, 4, 5, 1, 6, 0, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 8, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 1, 4, 3, 8, 7, 3, 7, 4, 0, 5, 8, 6, 1, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (62, 7, [4, 6, 5, 7, 0, 1, 8, 3, 2, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 2, 4, 7, 0, 5, 2, 6, 8, 4, 7, 1, 3, 3, 7, 4, 1, 5, 0, 6, 2, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (64, 7, [5, 7, 4, 0, 6, 1, 2, 8, 3, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 3, 2, 0, 3, 1, 5, 2, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 7, 4, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (67, 5, [6, 5, 4, 7, 0, 1, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 0, 3, 2, 6, 5, 4, 8, 1, 7, 4, 7, 5, 1, 8, 0, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (69, 6, [4, 6, 5, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 6, 3, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 2, 6, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (72, 1, [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 5, 1, 8, 3, 0, 6, 7, 4, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 1, 7, 4, 0, 5, 8, 6, 2, 3, 3, 8, 6, 1, 7, 2, 5, 0, 4]),
  (74, 6, [5, 4, 6, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 8, 0, 2, 4, 7, 1, 3, 5, 4, 3, 7, 5, 1, 8, 2, 6, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 6, 8, 3, 7, 2, 5, 0, 4]),
  (76, 7, [5, 6, 4, 0, 7, 1, 2, 8, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 3, 2, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 7, 8, 2, 5, 0, 4]),
  (77, 2, [5, 6, 4, 7, 0, 1, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 2, 3, 8, 0, 3, 1, 5, 0, 8, 6, 7, 4, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 2, 3, 1, 3, 6, 2, 7, 8, 5, 0, 4]),
  (78, 5, [5, 6, 4, 7, 0, 1, 2, 8, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 3, 2, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 3, 2, 6, 8, 4, 5, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 5, 6, 3, 7, 2, 8, 0, 4]),
  (79, 0, [6, 4, 5, 7, 1, 0, 3, 2, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 6, 0, 3, 4, 7, 1, 8, 5, 4, 3, 7, 5, 8, 1, 2, 6, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 3, 4, 8, 1, 7, 3, 7, 4, 1, 5, 8, 6, 0, 2, 1, 8, 6, 0, 7, 2, 5, 3, 4]),
  (80, 4, [7, 5, 4, 1, 6, 0, 3, 8, 2, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 2, 3, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 8, 3, 5, 1, 6, 2, 4, 1, 4, 6, 8, 7, 2, 5, 0, 3])
]

private def peerN (i j : Nat) : Bool :=
  (i != j) && ((i / 9 == j / 9) || (i % 9 == j % 9) ||
    ((i / 27 == j / 27) && (i % 9 / 3 == j % 9 / 3)))

private lemma peerN_sound (i j : Cell) (h : peerN i.val j.val = true) : peer i j = true := by
  unfold peerN at h
  unfold peer
  simpa [Fin.ext_iff] using h

private def toBoard (l : List Nat) : Board := fun i => ⟨l.getD i.val 0 % 9, Nat.mod_lt _ (by omega)⟩

private def nodup9 : List Nat → Bool
  | [] => true
  | x :: xs => (xs.all (fun y => x != y)) && nodup9 xs

private lemma nodup9_sound (xs : List Nat) (h : nodup9 xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [nodup9, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 a hm rfl, ih h.2⟩

private def rowVals (l : List Nat) (r : Nat) : List Nat :=
  (List.range 9).map fun c => l.getD (r * 9 + c) 0 % 9

private def colVals (l : List Nat) (c : Nat) : List Nat :=
  (List.range 9).map fun r => l.getD (r * 9 + c) 0 % 9

private def boxVals (l : List Nat) (b : Nat) : List Nat :=
  (List.range 9).map fun k => l.getD (((b / 3) * 3 + k / 3) * 9 + ((b % 3) * 3 + k % 3)) 0 % 9

private def checkSol (l : List Nat) : Bool :=
  (l.length == 81) &&
  (List.range 9).all (fun r => nodup9 (rowVals l r)) &&
  (List.range 9).all (fun c => nodup9 (colVals l c)) &&
  (List.range 9).all (fun b => nodup9 (boxVals l b))

private lemma get_ne_of_nodup_map (l : List Nat) (f : Nat → Nat)
    (h : nodup9 ((List.range 9).map fun k => l.getD (f k) 0 % 9) = true)
    {k1 k2 : Nat} (h1 : k1 < 9) (h2 : k2 < 9) (hne : k1 ≠ k2) :
    l.getD (f k1) 0 % 9 ≠ l.getD (f k2) 0 % 9 := by
  have hnd := nodup9_sound _ h
  have hp : ((List.range 9).map fun k => l.getD (f k) 0 % 9).Pairwise (· ≠ ·) := hnd
  rw [List.pairwise_iff_getElem] at hp
  have hlen : ((List.range 9).map fun k => l.getD (f k) 0 % 9).length = 9 := by simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hp k1 k2 (by omega) (by omega) hlt
    simpa using this
  · have := hp k2 k1 (by omega) (by omega) hgt
    exact (by simpa using this : _ ≠ _).symm

private lemma checkSol_sound (l : List Nat) (h : checkSol l = true) : valid (toBoard l) := by
  unfold checkSol at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨_, hrows⟩, hcols⟩, hboxs⟩
  intro i j hp heq
  have hv : l.getD i.val 0 % 9 = l.getD j.val 0 % 9 := congrArg Fin.val heq
  unfold peer at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
  rcases hp with ⟨hij, hcond⟩
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hi := i.isLt; have hj := j.isLt
  rcases hcond with (hr | hc) | ⟨hb1, hb2⟩
  · have hnd := hrows (i.val / 9) (by omega)
    have hdiff := get_ne_of_nodup_map l (fun c => (i.val / 9) * 9 + c) hnd
      (k1 := i.val % 9) (k2 := j.val % 9) (by omega) (by omega) (by omega)
    have ei : (i.val / 9) * 9 + i.val % 9 = i.val := by omega
    have ej : (i.val / 9) * 9 + j.val % 9 = j.val := by omega
    exact hdiff (by simpa [ei, ej] using hv)
  · have hnd := hcols (i.val % 9) (by omega)
    have hdiff := get_ne_of_nodup_map l (fun r => r * 9 + i.val % 9) hnd
      (k1 := i.val / 9) (k2 := j.val / 9) (by omega) (by omega) (by omega)
    have ei : (i.val / 9) * 9 + i.val % 9 = i.val := by omega
    have ej : (j.val / 9) * 9 + i.val % 9 = j.val := by omega
    exact hdiff (by simpa [ei, ej] using hv)
  · let b : Nat := (i.val / 27) * 3 + i.val % 9 / 3
    have hnd := hboxs b (by omega)
    let k1 : Nat := (i.val / 9 % 3) * 3 + i.val % 3
    let k2 : Nat := (j.val / 9 % 3) * 3 + j.val % 3
    have hdiff := get_ne_of_nodup_map l
      (fun k => ((b / 3) * 3 + k / 3) * 9 + ((b % 3) * 3 + k % 3)) hnd
      (k1 := k1) (k2 := k2) (by omega) (by omega) (by omega)
    have ei : ((b / 3) * 3 + k1 / 3) * 9 + ((b % 3) * 3 + k1 % 3) = i.val := by omega
    have ej : ((b / 3) * 3 + k2 / 3) * 9 + ((b % 3) * 3 + k2 % 3) = j.val := by omega
    exact hdiff (by simpa [ei, ej] using hv)

private def checkAgrees (gs : List Clue) (l : List Nat) : Bool :=
  gs.all fun c => l.getD c.1.val 0 % 9 == c.2.val

private lemma checkAgrees_sound (gs : List Clue) (l : List Nat) (h : checkAgrees gs l = true) :
    agrees gs (toBoard l) := by
  unfold checkAgrees at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  intro c hc
  exact Fin.ext (h c hc)

private def checkAltOne (gs : List Clue) (mainL : List Nat) (c : Clue) (a : Nat × Nat × List Nat) : Bool :=
  (a.1 == c.1.val) && (a.2.1 == c.2.val) &&
  checkSol a.2.2 && checkAgrees (gs.erase c) a.2.2 &&
  (a.2.2.getD c.1.val 0 % 9 != mainL.getD c.1.val 0 % 9)

private def checkAltList (gs : List Clue) (mainL : List Nat) (alts : List (Nat × Nat × List Nat)) : Bool :=
  (gs.length == alts.length) && (gs.zip alts).all fun p => checkAltOne gs mainL p.1 p.2

private def setCell (st : List Nat) (i d : Nat) : List Nat := st.set i d

private def witOk (st : List Nat) (cell skip1 skip2 : Nat) (wit : List Nat) : Bool :=
  (List.range 9).all fun d =>
    (d == skip1) || (d == skip2) ||
      (let j := wit.getD d 81
       peerN cell j && (st.getD j 9 == d))

private def applySteps (st : List Nat) : List (Nat × Nat × List Nat) → Option (List Nat)
  | [] => some st
  | (cell, dig, wit) :: rest =>
    if cell < 81 && dig < 9 && witOk st cell dig dig wit then
      applySteps (st.set cell dig) rest
    else none

private def Matches (st : List Nat) (b : Board) : Prop :=
  st.length = 81 ∧ ∀ i : Cell, st.getD i.val 9 < 9 → (b i).val = st.getD i.val 9

private lemma witOk_sound (st : List Nat) (b : Board) (hm : Matches st b)
    (cell skip1 skip2 : Nat) (hcell : cell < 81) (wit : List Nat)
    (hw : witOk st cell skip1 skip2 wit = true) (hv : valid b) :
    (b ⟨cell, hcell⟩).val = skip1 ∨ (b ⟨cell, hcell⟩).val = skip2 := by
  unfold witOk at hw
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
  have hspec := hw (b ⟨cell, hcell⟩).val (b ⟨cell, hcell⟩).isLt
  rcases hspec with (h1 | h2) | ⟨hp, hval⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · have hjlt : wit.getD (b ⟨cell, hcell⟩).val 81 < 81 := by
      by_contra hge
      have hstlen : st.length = 81 := hm.1
      have h9 : st.getD (wit.getD (b ⟨cell, hcell⟩).val 81) 9 = 9 := by
        rw [List.getD_eq_default]
        omega
      rw [h9] at hval
      have := (b ⟨cell, hcell⟩).isLt
      omega
    let j : Cell := ⟨wit.getD (b ⟨cell, hcell⟩).val 81, hjlt⟩
    have hbj : (b j).val = (b ⟨cell, hcell⟩).val := by
      have hlt_j : st.getD j.val 9 < 9 := by
        dsimp [j]
        rw [hval]
        exact (b ⟨cell, hcell⟩).isLt
      have := hm.2 j hlt_j
      dsimp [j] at this
      rw [hval] at this
      exact this
    exact False.elim (hv ⟨cell, hcell⟩ j (peerN_sound ⟨cell, hcell⟩ j hp) (Fin.ext hbj.symm))

private lemma Matches_set (st : List Nat) (b : Board) (hm : Matches st b)
    (cell dig : Nat) (hcell : cell < 81) (hdig : dig < 9) (hb : (b ⟨cell, hcell⟩).val = dig) :
    Matches (st.set cell dig) b := by
  refine ⟨by simp [hm.1], ?_⟩
  intro i hi
  by_cases heq : i.val = cell
  · have hi_eq : i = ⟨cell, hcell⟩ := Fin.ext heq
    subst hi_eq
    have hstlen : st.length = 81 := hm.1
    have hget : (st.set cell dig).getD cell 9 = dig := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : cell < st.length)]
    rw [hget, hb]
  · have hget : (st.set cell dig).getD i.val 9 = st.getD i.val 9 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq)]
    rw [hget] at hi ⊢
    exact hm.2 i hi

private lemma applySteps_sound (steps : List (Nat × Nat × List Nat)) (st st' : List Nat)
    (b : Board) (hv : valid b) (hm : Matches st b) (ha : applySteps st steps = some st') :
    Matches st' b := by
  induction steps generalizing st with
  | nil => simp [applySteps] at ha; subst ha; exact hm
  | cons s rest ih =>
    rcases s with ⟨cell, dig, wit⟩
    unfold applySteps at ha
    split_ifs at ha with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hcell, hdig⟩, hw⟩
      have hbv := witOk_sound st b hm cell dig dig hcell wit hw hv
      have hb : (b ⟨cell, hcell⟩).val = dig := by rcases hbv with h | h <;> exact h
      exact ih (st.set cell dig) (Matches_set st b hm cell dig hcell hdig hb) ha

private inductive Cert where
  | contra (steps : List (Nat × Nat × List Nat)) (cell : Nat) (wit : List Nat)
  | done (steps : List (Nat × Nat × List Nat))
  | branch (steps : List (Nat × Nat × List Nat)) (cell d1 d2 : Nat) (wit : List Nat)
      (c1 c2 : Cert)

private def checkCert (st : List Nat) (target : List Nat) : Cert → Bool
  | .contra steps cell wit =>
    match applySteps st steps with
    | some st' => (cell < 81) && witOk st' cell 9 9 wit
    | none => false
  | .done steps =>
    match applySteps st steps with
    | some st' => (List.range 81).all fun i => (st'.getD i 9 == target.getD i 0 % 9)
    | none => false
  | .branch steps cell d1 d2 wit c1 c2 =>
    match applySteps st steps with
    | some st' =>
      (cell < 81) && (d1 < 9) && (d2 < 9) && witOk st' cell d1 d2 wit &&
        checkCert (st'.set cell d1) target c1 && checkCert (st'.set cell d2) target c2
    | none => false

private lemma checkCert_sound (cert : Cert) (st target : List Nat) (b : Board)
    (hv : valid b) (hm : Matches st b) (hc : checkCert st target cert = true) :
    b = toBoard target := by
  induction cert generalizing st with
  | contra steps cell wit =>
    unfold checkCert at hc
    cases ha : applySteps st steps with
    | none => simp [ha] at hc
    | some st' =>
      simp only [ha, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hm' := applySteps_sound steps st st' b hv hm ha
      have hbv := witOk_sound st' b hm' cell 9 9 hc.1 wit hc.2 hv
      have := (b ⟨cell, hc.1⟩).isLt
      omega
  | done steps =>
    unfold checkCert at hc
    cases ha : applySteps st steps with
    | none => simp [ha] at hc
    | some st' =>
      simp only [ha, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
      have hm' := applySteps_sound steps st st' b hv hm ha
      funext i
      apply Fin.ext
      have hi := hc i.val i.isLt
      have hlt : st'.getD i.val 9 < 9 := by rw [hi]; exact Nat.mod_lt _ (by omega)
      have := hm'.2 i hlt
      rw [hi] at this
      simpa [toBoard] using this
  | branch steps cell d1 d2 wit c1 c2 ih1 ih2 =>
    unfold checkCert at hc
    cases ha : applySteps st steps with
    | none => simp [ha] at hc
    | some st' =>
      simp only [ha, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨hcell, hd1⟩, hd2⟩, hw⟩, hc1⟩, hc2⟩
      have hm' := applySteps_sound steps st st' b hv hm ha
      rcases witOk_sound st' b hm' cell d1 d2 hcell wit hw hv with h1 | h2
      · exact ih1 (st'.set cell d1) (Matches_set st' b hm' cell d1 hcell hd1 h1) hc1
      · exact ih2 (st'.set cell d2) (Matches_set st' b hm' cell d2 hcell hd2 h2) hc2

private def initState : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9, 2, 3, 4, 5, 6, 9, 2, 3, 4, 9, 5, 0, 7, 1, 9, 9, 0, 9, 4, 7, 1, 9, 5, 9, 9, 7, 5, 9, 9, 9, 9, 0, 9, 1, 9, 9, 9, 6, 9, 4, 9, 9, 9, 2, 6, 9, 4, 9, 1, 7, 9, 7, 9, 9, 5, 9, 6, 9, 9, 1, 9, 6, 9, 7, 2, 5, 0, 4]

private def myCert : Cert :=
  Cert.branch [] 9 7 8 [10, 11, 13, 14, 15, 16, 17, 0, 0]
    (
      Cert.branch [(12, 8, [10, 11, 13, 14, 15, 16, 17, 9, 0]), (22, 6, [24, 26, 13, 14, 21, 23, 0, 25, 12]), (18, 8, [10, 11, 19, 20, 21, 23, 22, 9, 0]), (75, 3, [79, 72, 77, 0, 21, 39, 57, 76, 12]), (30, 2, [29, 33, 0, 75, 21, 35, 50, 32, 12]), (48, 0, [0, 46, 30, 75, 21, 39, 50, 32, 12]), (66, 1, [48, 0, 30, 75, 21, 39, 57, 64, 12]), (3, 7, [48, 66, 13, 14, 21, 23, 22, 0, 12]), (73, 8, [10, 46, 19, 75, 80, 78, 74, 64, 0]), (65, 4, [29, 11, 56, 20, 0, 67, 69, 38, 73]), (2, 5, [10, 11, 19, 20, 65, 0, 74, 3, 18]), (47, 8, [29, 11, 56, 20, 52, 2, 50, 38, 0]), (49, 3, [48, 46, 13, 0, 31, 39, 22, 32, 47]), (53, 2, [44, 26, 0, 49, 52, 35, 17, 62, 47]), (45, 5, [29, 46, 53, 49, 52, 0, 50, 9, 18]), (51, 7, [24, 33, 53, 49, 15, 35, 50, 0, 47])] 0 4 6 [10, 11, 19, 20, 0, 2, 0, 3, 18]
        (
          Cert.done [(1, 6, [10, 11, 19, 20, 0, 2, 0, 3, 18]), (28, 3, [10, 33, 19, 0, 31, 35, 1, 32, 47]), (27, 6, [29, 33, 30, 28, 0, 35, 0, 9, 18]), (34, 8, [29, 33, 30, 28, 31, 16, 27, 25, 0]), (36, 2, [29, 46, 0, 28, 0, 39, 27, 9, 18]), (37, 4, [10, 46, 19, 28, 0, 39, 1, 38, 47]), (42, 3, [24, 33, 36, 0, 15, 35, 69, 38, 34]), (43, 6, [44, 33, 36, 42, 37, 16, 0, 25, 34]), (55, 5, [10, 46, 19, 28, 37, 0, 1, 62, 73]), (60, 8, [24, 33, 56, 42, 15, 55, 57, 51, 0]), (6, 2, [24, 26, 0, 42, 0, 2, 1, 3, 60]), (7, 3, [24, 26, 6, 0, 0, 2, 1, 3, 34]), (8, 8, [24, 26, 6, 7, 0, 2, 1, 3, 0]), (58, 0, [0, 61, 13, 49, 31, 55, 22, 62, 60]), (4, 1, [58, 0, 6, 7, 0, 2, 1, 3, 8]), (5, 0, [0, 4, 6, 7, 0, 2, 1, 3, 8]), (40, 8, [44, 4, 13, 42, 31, 39, 22, 32, 0]), (41, 1, [5, 0, 30, 14, 31, 23, 43, 32, 40]), (54, 3, [58, 61, 36, 0, 0, 45, 27, 9, 18]), (63, 0, [0, 66, 36, 54, 0, 45, 27, 9, 18]), (68, 8, [5, 41, 77, 14, 59, 23, 50, 32, 0]), (70, 2, [63, 61, 0, 7, 52, 16, 43, 25, 34]), (71, 3, [44, 26, 53, 0, 65, 35, 17, 62, 8])]
        )
        (
          Cert.contra [(1, 4, [10, 11, 19, 20, 0, 2, 0, 3, 18]), (27, 3, [29, 33, 30, 0, 31, 35, 0, 9, 18]), (28, 6, [10, 33, 19, 27, 1, 35, 0, 32, 47])] 37 [10, 46, 19, 27, 1, 39, 28, 38, 47]
        )
    )
    (
      Cert.branch [(12, 7, [10, 11, 13, 14, 15, 16, 17, 0, 9]), (18, 6, [10, 11, 19, 20, 21, 23, 0, 25, 9]), (22, 8, [24, 26, 13, 14, 21, 23, 18, 12, 0])] 1 4 5 [10, 11, 19, 20, 0, 0, 18, 64, 9]
        (
          Cert.branch [(2, 5, [10, 11, 19, 20, 1, 0, 18, 38, 9]), (0, 7, [10, 11, 19, 20, 1, 2, 18, 0, 9]), (47, 8, [29, 11, 56, 20, 52, 2, 50, 38, 0]), (65, 4, [29, 11, 56, 20, 0, 2, 69, 38, 47])] 3 0 1 [0, 0, 13, 14, 1, 2, 57, 0, 22]
            (
              Cert.contra [(5, 1, [3, 0, 13, 14, 1, 2, 50, 0, 22]), (4, 6, [3, 5, 13, 14, 1, 2, 0, 0, 22]), (41, 8, [44, 5, 77, 14, 31, 23, 50, 32, 0]), (68, 0, [0, 5, 77, 14, 59, 23, 50, 32, 41]), (58, 3, [68, 61, 13, 0, 31, 67, 4, 62, 22]), (40, 1, [44, 0, 13, 58, 31, 39, 4, 32, 22]), (49, 0, [0, 40, 13, 58, 31, 39, 4, 32, 22]), (60, 8, [24, 33, 56, 58, 15, 78, 57, 62, 0]), (55, 5, [10, 46, 19, 58, 1, 0, 57, 62, 60]), (54, 0, [0, 61, 56, 58, 59, 55, 18, 0, 9]), (63, 3, [54, 72, 56, 0, 65, 55, 18, 0, 9]), (27, 2, [29, 33, 0, 63, 31, 35, 18, 0, 9]), (30, 3, [3, 33, 27, 0, 21, 35, 50, 12, 41]), (28, 6, [10, 33, 19, 30, 1, 35, 0, 32, 47]), (34, 8, [29, 33, 27, 30, 31, 16, 28, 25, 0]), (36, 4, [29, 40, 27, 63, 0, 39, 18, 0, 9]), (37, 3, [10, 40, 19, 0, 1, 39, 28, 38, 41]), (42, 2, [24, 33, 0, 37, 15, 35, 69, 38, 34]), (6, 3, [3, 5, 42, 0, 1, 2, 4, 0, 60]), (7, 2, [3, 5, 0, 6, 1, 2, 4, 0, 34])] 70 [68, 61, 7, 63, 52, 16, 69, 25, 34]
            )
            (
              Cert.branch [(5, 0, [0, 3, 13, 14, 1, 2, 50, 0, 22]), (4, 6, [5, 3, 13, 14, 1, 2, 0, 0, 22])] 27 2 3 [29, 33, 0, 0, 31, 35, 18, 0, 9]
                (
                  Cert.branch [] 28 3 6 [10, 33, 19, 0, 1, 35, 0, 32, 47]
                    (
                      Cert.contra [(30, 8, [29, 3, 27, 28, 21, 35, 50, 12, 0]), (34, 6, [29, 33, 27, 28, 31, 16, 0, 25, 30]), (36, 4, [29, 46, 27, 28, 0, 39, 18, 0, 9]), (37, 6, [10, 46, 19, 28, 1, 39, 0, 38, 47]), (41, 1, [5, 0, 77, 14, 31, 23, 37, 32, 30]), (40, 3, [44, 41, 13, 0, 31, 39, 4, 32, 22]), (45, 5, [29, 46, 27, 28, 36, 0, 18, 0, 9]), (49, 0, [0, 41, 13, 40, 31, 39, 4, 32, 22])] 58 [49, 61, 13, 40, 31, 67, 4, 62, 22]
                    )
                    (
                      Cert.contra [(37, 3, [10, 46, 19, 0, 1, 39, 28, 38, 47]), (36, 4, [29, 46, 27, 37, 0, 39, 18, 0, 9]), (40, 1, [44, 0, 13, 37, 31, 39, 4, 32, 22]), (41, 8, [5, 40, 77, 14, 31, 23, 50, 32, 0]), (30, 3, [29, 3, 27, 0, 21, 35, 28, 12, 41]), (34, 8, [29, 33, 27, 30, 31, 16, 28, 25, 0]), (42, 2, [24, 33, 0, 37, 15, 35, 69, 38, 34]), (43, 6, [44, 33, 42, 37, 36, 16, 0, 25, 34]), (45, 5, [29, 46, 27, 37, 36, 0, 18, 0, 9]), (49, 0, [0, 40, 13, 30, 31, 39, 4, 32, 22]), (48, 2, [49, 3, 0, 30, 21, 39, 50, 12, 41]), (53, 3, [44, 26, 42, 0, 52, 35, 17, 62, 34]), (51, 7, [24, 33, 42, 53, 15, 35, 43, 0, 34]), (58, 3, [49, 40, 13, 0, 31, 67, 4, 62, 22]), (54, 0, [0, 61, 27, 58, 36, 45, 18, 0, 9]), (60, 8, [24, 33, 42, 58, 15, 78, 57, 51, 0]), (6, 3, [5, 3, 42, 0, 1, 2, 4, 0, 60]), (7, 2, [5, 3, 0, 6, 1, 2, 4, 0, 34]), (8, 8, [5, 3, 7, 6, 1, 2, 4, 0, 0]), (55, 5, [10, 46, 19, 37, 1, 0, 28, 62, 60]), (63, 3, [54, 72, 27, 0, 36, 45, 18, 0, 9])] 70 [79, 61, 7, 63, 52, 16, 43, 25, 34]
                    )
                )
                (
                  Cert.contra [(28, 6, [10, 33, 19, 27, 1, 35, 0, 32, 47])] 37 [10, 46, 19, 27, 1, 39, 28, 38, 47]
                )
            )
        )
        (
          Cert.contra [(2, 4, [10, 11, 19, 20, 0, 1, 18, 38, 9]), (0, 7, [10, 11, 19, 20, 2, 1, 18, 0, 9]), (65, 8, [29, 11, 56, 20, 2, 67, 69, 38, 0]), (47, 5, [29, 11, 56, 20, 2, 0, 50, 38, 65]), (55, 3, [10, 46, 19, 0, 59, 1, 57, 62, 65])] 73 [10, 46, 19, 55, 80, 1, 74, 64, 65]
        )
    )

private lemma h_len : myGivens.length = 40 := by decide
private lemma h_nodup : (myGivens.map Prod.fst).Nodup := by decide
private lemma h_main_valid : checkSol mainSolL = true := by decide +kernel
private lemma h_main_agrees : checkAgrees myGivens mainSolL = true := by decide +kernel
private lemma h_cert : checkCert initState mainSolL myCert = true := by decide +kernel
private lemma h_alts : checkAltList myGivens mainSolL altSolsL = true := by decide +kernel
private lemma h_init_mem : ∀ j : Fin 81,
    initState.getD j.val 9 = 9 ∨
      myGivens.any (fun c => (c.1 == j) && (c.2.val == initState.getD j.val 9)) = true := by
  decide

private lemma h_init_match : ∀ b : Board, agrees myGivens b → Matches initState b := by
  intro b hag
  refine ⟨by decide, ?_⟩
  intro i hi
  have hm := (h_init_mem i).resolve_left (by omega)
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨c, hc, h1, h2⟩
  have := hag c hc
  rw [h1] at this
  rw [← h2, ← this]

theorem OMA.solution :
    type_of% @OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle.main := by
  refine ⟨myGivens, h_len, h_nodup, ?_, ?_⟩
  · refine ⟨toBoard mainSolL, ⟨checkSol_sound _ h_main_valid, checkAgrees_sound _ _ h_main_agrees⟩, ?_⟩
    intro b ⟨hv, hag⟩
    exact checkCert_sound myCert initState mainSolL b hv (h_init_match b hag) h_cert
  · intro c hc
    have h := h_alts
    unfold checkAltList at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨hlen, hall⟩
    obtain ⟨idx, hidx, hci_eq⟩ := List.mem_iff_getElem.mp hc
    have hp_mem : (myGivens[idx], altSolsL[idx]'(by omega)) ∈ myGivens.zip altSolsL := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by rw [List.length_zip]; omega, by simp [List.getElem_zip]⟩
    have hone := hall _ hp_mem
    unfold checkAltOne at hone
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hci_eq] at hone
    rcases hone with ⟨⟨⟨⟨hci, hcd⟩, hsol⟩, hag⟩, hdiff⟩
    set al := (altSolsL[idx]'(by omega)).2.2
    refine ⟨toBoard mainSolL, toBoard al, ?_, ?_, ?_⟩
    · intro heq
      have := congrArg Fin.val (congrFun heq c.1)
      simp only [toBoard] at this
      exact hdiff this.symm
    · exact ⟨checkSol_sound _ h_main_valid, fun c' hc' => checkAgrees_sound _ _ h_main_agrees c' (List.mem_of_mem_erase hc')⟩
    · exact ⟨checkSol_sound _ hsol, checkAgrees_sound _ _ hag⟩
