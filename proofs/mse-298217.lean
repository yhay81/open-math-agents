-- snap 50: ((1, -1), 0, False, 7)
-- snap 100: ((0, 0), 1, True, 9)
-- snap 200: ((-1, 1), 0, False, 13)
import OMAStatements.S_mse_298217
import Mathlib

open OMA.S_mse_298217

private lemma run_add (a b : ℕ) : run (a + b) = step^[b] (run a) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, run, ih, ← Function.iterate_succ_apply' step b (run a)]

private lemma r25 : run 25 = ⟨(-1, 0), 1, false, [(-2, 0), (-1, 2), (-1, 0), (1, 1), (0, -1)]⟩ := by rfl
private lemma r50 : run 50 = ⟨(1, -1), 0, false, [(1, -2), (1, 0), (-1, -1), (-2, 0), (0, 0), (-1, 2), (1, 1)]⟩ := by
  rw [show 50 = 25 + 25 from rfl, run_add, r25]; rfl
private lemma r75 : run 75 = ⟨(-1, -2), 2, true, [(-1, 0), (-1, -2), (0, 1), (0, -1), (1, -2), (-2, 0), (-1, 2), (1, 1)]⟩ := by
  rw [show 75 = 50 + 25 from rfl, run_add, r50]; rfl
private lemma r100 : run 100 = ⟨(0, 0), 1, true, [(1, -1), (-1, -1), (-2, -2), (-1, 0), (0, 1), (1, -2), (-2, 0), (-1, 2), (1, 1)]⟩ := by
  rw [show 100 = 75 + 25 from rfl, run_add, r75]; rfl
private lemma r125 : run 125 = ⟨(-1, -2), 2, true, [(-1, 0), (-2, 1), (1, -1), (-2, -2), (0, 1), (1, -2), (-1, 2), (1, 1)]⟩ := by
  rw [show 125 = 100 + 25 from rfl, run_add, r100]; rfl
private lemma r150 : run 150 = ⟨(-3, 1), 2, false, [(-1, 1), (0, 0), (-2, 0), (-1, -2), (1, -1), (-2, -2), (0, 1), (1, -2), (-1, 2), (1, 1)]⟩ := by
  rw [show 150 = 125 + 25 from rfl, run_add, r125]; rfl
private lemma r175 : run 175 = ⟨(-1, 2), 0, true, [(-2, -1), (-2, 1), (-3, 2), (0, 0), (-1, -2), (1, -1), (-2, -2), (0, 1), (1, -2), (-1, 2), (1, 1)]⟩ := by
  rw [show 175 = 150 + 25 from rfl, run_add, r150]; rfl
private lemma r200 : run 200 = ⟨(-1, 1), 0, false, [(-1, 0), (-3, 1), (-1, 1), (0, 2), (-2, -1), (-3, 2), (0, 0), (-1, -2), (1, -1), (-2, -2), (0, 1), (1, -2), (1, 1)]⟩ := by
  rw [show 200 = 175 + 25 from rfl, run_add, r175]; rfl

theorem OMA.solution : type_of% @OMA.S_mse_298217.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_mse_298217.snapshot, r50]
  · simp [OMA.S_mse_298217.snapshot, r100]
  · simp [OMA.S_mse_298217.snapshot, r200]
