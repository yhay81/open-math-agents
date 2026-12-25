import OMAStatements.S_mo_342000
import Mathlib

private def witness1 (n : ℕ) : ℕ :=
  match n with
  | 3 => 1
  | 5 => 1
  | 7 => 1
  | 9 => 2
  | 11 => 1
  | 13 => 3
  | 15 => 1
  | 17 => 1
  | 19 => 2
  | 21 => 1
  | 23 => 3
  | 25 => 1
  | 27 => 1
  | 29 => 2
  | 31 => 5
  | 33 => 4
  | 35 => 2
  | 37 => 1
  | 39 => 2
  | 41 => 1
  | 43 => 3
  | 45 => 4
  | 47 => 2
  | 49 => 2
  | 51 => 5
  | 53 => 4
  | 55 => 1
  | 57 => 1
  | 59 => 2
  | 61 => 3
  | 63 => 5
  | 65 => 3
  | 67 => 1
  | 69 => 2
  | 71 => 6
  | 73 => 3
  | 75 => 1
  | 77 => 5
  | 79 => 4
  | 81 => 5
  | 83 => 4
  | 85 => 1
  | 87 => 2
  | 89 => 2
  | 91 => 1
  | 93 => 4
  | 95 => 1
  | 97 => 2
  | 99 => 2
  | _ => 0

private def witness2 (a : ℕ) : ℕ :=
  match a with
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 1
  | 11 => 4
  | 12 => 7
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 2
  | 18 => 5
  | 19 => 6
  | 20 => 1
  | 21 => 4
  | 22 => 5
  | 23 => 8
  | 24 => 1
  | 25 => 4
  | 26 => 1
  | 27 => 2
  | 28 => 5
  | 29 => 4
  | 30 => 11
  | 31 => 4
  | 32 => 3
  | 33 => 2
  | 34 => 5
  | 35 => 2
  | 36 => 1
  | 37 => 2
  | 38 => 3
  | 39 => 10
  | 40 => 1
  | 41 => 4
  | 42 => 5
  | 43 => 8
  | 44 => 9
  | 45 => 2
  | 46 => 5
  | 47 => 2
  | 48 => 13
  | 49 => 4
  | 50 => 7
  | _ => 0

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_342000.main := by
  refine ⟨?_, ?_⟩
  · intro n hn3 hn100 hodd
    have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hw1 : (List.range' 3 97).all (fun k =>
        !(decide (k % 2 = 1)) || (decide (0 < witness1 k) && decide (witness1 k < k))) = true := by
      decide +kernel
    have hmem : n ∈ List.range' 3 97 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
    have hn_chk := List.all_eq_true.mp hw1 n hmem
    simp only [hodd', decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hn_chk
    obtain ⟨hpos, hlt⟩ := hn_chk
    refine ⟨witness1 n, n - witness1 n, hpos, Nat.sub_pos_of_lt hlt, Nat.add_sub_cancel' hlt.le, ?_⟩
    interval_cases n
    all_goals first | omega | (dsimp [witness1]; norm_num)
  · intro a ha0 ha50
    refine ⟨witness2 a, ?_, ?_⟩
    · interval_cases a <;> decide
    · interval_cases a <;> (dsimp [witness2]; norm_num)
