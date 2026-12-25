import OMAStatements.S_mo_96334
import Mathlib

open OMA.S_mo_96334

private lemma egyptCount_1 : egyptCount 1 = 1 := by
  have hS :
      ((Fintype.piFinset fun k : Fin 1 => Finset.range (k.val + 2)).filter
        (fun b : Fin 1 → ℕ => ∑ k : Fin 1, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)) =
      {![1]} := by
    ext b
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hsum⟩
      have h0 : b 0 = 1 := by
        have hq : (b 0 : ℚ) = 1 := by simpa using hsum
        exact_mod_cast hq
      ext i; fin_cases i; exact h0
    · rintro rfl
      exact ⟨fun i => by fin_cases i; decide, by norm_num⟩
  rw [egyptCount, hS]
  rfl

private lemma egyptCount_2 : egyptCount 2 = 2 := by
  have hS :
      ((Fintype.piFinset fun k : Fin 2 => Finset.range (k.val + 2)).filter
        (fun b : Fin 2 → ℕ => ∑ k : Fin 2, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)) =
      {![1, 0], ![0, 2]} := by
    ext b
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hsum⟩
      have hlin : 2 * b 0 + b 1 = 2 := by
        have hq : (2 : ℚ) * b 0 + b 1 = 2 := by
          have := congrArg (fun x : ℚ => 2 * x) hsum
          norm_num [add_mul, mul_add] at this
          linarith
        exact_mod_cast hq
      have h0 : b 0 < 2 := hb 0
      have h1 : b 1 < 3 := hb 1
      have : (b 0 = 1 ∧ b 1 = 0) ∨ (b 0 = 0 ∧ b 1 = 2) := by omega
      rcases this with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · left; ext i; fin_cases i <;> simp [e0, e1]
      · right; ext i; fin_cases i <;> simp [e0, e1]
    · rintro (rfl | rfl) <;> refine ⟨fun i => by fin_cases i <;> decide, by norm_num⟩
  rw [egyptCount, hS, Finset.card_pair]
  intro h; have := congrFun h 0; norm_num at this

private lemma egyptCount_3 : egyptCount 3 = 3 := by
  let T : Finset (Fin 3 → ℕ) := {![1, 0, 0], ![0, 2, 0], ![0, 0, 3]}
  have hS :
      ((Fintype.piFinset fun k : Fin 3 => Finset.range (k.val + 2)).filter
        (fun b : Fin 3 → ℕ => ∑ k : Fin 3, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)) = T := by
    ext b
    simp only [T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_three,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hsum⟩
      have hlin : 6 * b 0 + 3 * b 1 + 2 * b 2 = 6 := by
        have hq : (6 : ℚ) * b 0 + 3 * b 1 + 2 * b 2 = 6 := by
          have := congrArg (fun x : ℚ => 6 * x) hsum
          norm_num [mul_add] at this
          linarith
        exact_mod_cast hq
      have h0 : b 0 < 2 := hb 0
      have h1 : b 1 < 3 := hb 1
      have h2 : b 2 < 4 := hb 2
      have : (b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 0) ∨
             (b 0 = 0 ∧ b 1 = 2 ∧ b 2 = 0) ∨
             (b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 3) := by omega
      rcases this with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · left; ext i; fin_cases i <;> simp [e0, e1, e2]
      · right; left; ext i; fin_cases i <;> simp [e0, e1, e2]
      · right; right; ext i; fin_cases i <;> simp [e0, e1, e2]
    · rintro (rfl | rfl | rfl) <;> refine ⟨fun i => by fin_cases i <;> decide, by simp [Matrix.cons_val] <;> norm_num⟩
  rw [egyptCount, hS]
  have h01 : (![1, 0, 0] : Fin 3 → ℕ) ≠ ![0, 2, 0] := by intro h; have := congrFun h 0; norm_num at this
  have h02 : (![1, 0, 0] : Fin 3 → ℕ) ≠ ![0, 0, 3] := by intro h; have := congrFun h 0; norm_num at this
  have h12 : (![0, 2, 0] : Fin 3 → ℕ) ≠ ![0, 0, 3] := by intro h; have := congrFun h 1; norm_num at this
  simp [T, h01, h02, h12]

private lemma egyptCount_4 : egyptCount 4 = 5 := by
  let L : List (Fin 4 → ℕ) :=
    [![1, 0, 0, 0], ![0, 2, 0, 0], ![0, 1, 0, 2], ![0, 0, 3, 0], ![0, 0, 0, 4]]
  have hS :
      ((Fintype.piFinset fun k : Fin 4 => Finset.range (k.val + 2)).filter
        (fun b : Fin 4 → ℕ => ∑ k : Fin 4, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)) = L.toFinset := by
    ext b
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hb, hsum⟩
      have hlin : 12 * b 0 + 6 * b 1 + 4 * b 2 + 3 * b 3 = 12 := by
        have hq : (12 : ℚ) * b 0 + 6 * b 1 + 4 * b 2 + 3 * b 3 = 12 := by
          have := congrArg (fun x : ℚ => 12 * x) hsum
          norm_num [mul_add] at this
          linarith
        exact_mod_cast hq
      have h0 : b 0 < 2 := hb 0
      have h1 : b 1 < 3 := hb 1
      have h2 : b 2 < 4 := hb 2
      have h3 : b 3 < 5 := hb 3
      have hcases :
          (b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 0) ∨
          (b 0 = 0 ∧ b 1 = 2 ∧ b 2 = 0 ∧ b 3 = 0) ∨
          (b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 0 ∧ b 3 = 2) ∨
          (b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 3 ∧ b 3 = 0) ∨
          (b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 4) := by omega
      rcases hcases with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
        ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
      · left; ext i; fin_cases i <;> simp [e0, e1, e2, e3]
      · right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3]
      · right; right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3]
      · right; right; right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3]
      · right; right; right; right; ext i; fin_cases i <;> simp [e0, e1, e2, e3]
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨fun i => by fin_cases i <;> decide, by simp [Matrix.cons_val] <;> norm_num⟩
  have hnd : L.Nodup := by decide +kernel
  rw [egyptCount, hS, List.toFinset_card_of_nodup hnd]
  rfl

private lemma egyptCount_5 : egyptCount 5 = 6 := by
  let L : List (Fin 5 → ℕ) :=
    [![1, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 1, 0, 2, 0],
     ![0, 0, 3, 0, 0], ![0, 0, 0, 4, 0], ![0, 0, 0, 0, 5]]
  have hS :
      ((Fintype.piFinset fun k : Fin 5 => Finset.range (k.val + 2)).filter
        (fun b : Fin 5 → ℕ => ∑ k : Fin 5, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)) = L.toFinset := by
    ext b
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_five,
      List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hb, hsum⟩
      have hlin : 60 * b 0 + 30 * b 1 + 20 * b 2 + 15 * b 3 + 12 * b 4 = 60 := by
        have hq : (60 : ℚ) * b 0 + 30 * b 1 + 20 * b 2 + 15 * b 3 + 12 * b 4 = 60 := by
          have := congrArg (fun x : ℚ => 60 * x) hsum
          norm_num [mul_add] at this
          linarith
        exact_mod_cast hq
      have h0 : b 0 < 2 := hb 0
      have h1 : b 1 < 3 := hb 1
      have h2 : b 2 < 4 := hb 2
      have h3 : b 3 < 5 := hb 3
      have h4 : b 4 < 6 := hb 4
      have h4e : b 4 = 0 ∨ b 4 = 5 := by
        have : (12 * b 4) % 5 = 0 := by omega
        omega
      have h3e : b 3 = 0 ∨ b 3 = 2 ∨ b 3 = 4 := by
        have : (15 * b 3) % 2 = 0 := by omega
        omega
      rcases h4e with e4 | e4
      · rcases h3e with e3 | e3 | e3
        · have e2c : b 2 = 0 ∨ b 2 = 3 := by
            have : (20 * b 2) % 3 = 0 := by omega
            omega
          rcases e2c with e2 | e2
          · have e0c : b 0 = 0 ∨ b 0 = 1 := by omega
            rcases e0c with e0 | e0
            · have e1 : b 1 = 2 := by omega
              right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4]
            · have e1 : b 1 = 0 := by omega
              left; ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4]
          · have e0 : b 0 = 0 := by omega
            have e1 : b 1 = 0 := by omega
            right; right; right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4]
        · have e0 : b 0 = 0 := by omega
          have e1 : b 1 = 1 := by omega
          have e2 : b 2 = 0 := by omega
          right; right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4]
        · have e0 : b 0 = 0 := by omega
          have e1 : b 1 = 0 := by omega
          have e2 : b 2 = 0 := by omega
          right; right; right; right; left; ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4]
      · have e0 : b 0 = 0 := by omega
        have e1 : b 1 = 0 := by omega
        have e2 : b 2 = 0 := by omega
        have e3 : b 3 = 0 := by omega
        right; right; right; right; right; ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨fun i => by fin_cases i <;> decide, by simp [Matrix.cons_val] <;> norm_num⟩
  have hnd : L.Nodup := by decide +kernel
  rw [egyptCount, hS, List.toFinset_card_of_nodup hnd]
  rfl

private lemma egyptCount_6 : egyptCount 6 = 13 := by
  let L : List (Fin 6 → ℕ) :=
    [![1, 0, 0, 0, 0, 0],
     ![0, 2, 0, 0, 0, 0],
     ![0, 1, 1, 0, 0, 1],
     ![0, 1, 0, 2, 0, 0],
     ![0, 1, 0, 0, 0, 3],
     ![0, 0, 3, 0, 0, 0],
     ![0, 0, 2, 0, 0, 2],
     ![0, 0, 1, 2, 0, 1],
     ![0, 0, 1, 0, 0, 4],
     ![0, 0, 0, 4, 0, 0],
     ![0, 0, 0, 2, 0, 3],
     ![0, 0, 0, 0, 5, 0],
     ![0, 0, 0, 0, 0, 6]]
  have hS :
      ((Fintype.piFinset fun k : Fin 6 => Finset.range (k.val + 2)).filter
        (fun b : Fin 6 → ℕ => ∑ k : Fin 6, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)) = L.toFinset := by
    ext b
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_six,
      List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hb, hsum⟩
      have hlin : 60 * b 0 + 30 * b 1 + 20 * b 2 + 15 * b 3 + 12 * b 4 + 10 * b 5 = 60 := by
        have hq : (60 : ℚ) * b 0 + 30 * b 1 + 20 * b 2 + 15 * b 3 + 12 * b 4 + 10 * b 5 = 60 := by
          have := congrArg (fun x : ℚ => 60 * x) hsum
          norm_num [mul_add] at this
          linarith
        exact_mod_cast hq
      have h0 : b 0 < 2 := hb 0
      have h1 : b 1 < 3 := hb 1
      have h2 : b 2 < 4 := hb 2
      have h3 : b 3 < 5 := hb 3
      have h4 : b 4 < 6 := hb 4
      have h5 : b 5 < 7 := hb 5
      have h4cases : b 4 = 0 ∨ b 4 = 5 := by
        have : (12 * b 4) % 5 = 0 := by omega
        omega
      have h3cases : b 3 = 0 ∨ b 3 = 2 ∨ b 3 = 4 := by
        have : (15 * b 3) % 2 = 0 := by omega
        omega
      rcases h4cases with e4 | e4
      · rcases h3cases with e3 | e3 | e3
        · have h01 : 60 * b 0 + 30 * b 1 + 20 * b 2 + 10 * b 5 = 60 := by omega
          have e0c : b 0 = 0 ∨ b 0 = 1 := by omega
          rcases e0c with e0 | e0
          · have h125 : 3 * b 1 + 2 * b 2 + b 5 = 6 := by omega
            have e1c : b 1 = 0 ∨ b 1 = 1 ∨ b 1 = 2 := by omega
            rcases e1c with e1 | e1 | e1
            · have e2c : b 2 = 0 ∨ b 2 = 1 ∨ b 2 = 2 ∨ b 2 = 3 := by omega
              rcases e2c with e2 | e2 | e2 | e2
              · have e5 : b 5 = 6 := by omega
                have : b = ![0, 0, 0, 0, 0, 6] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
                rw [this]; simp
              · have e5 : b 5 = 4 := by omega
                have : b = ![0, 0, 1, 0, 0, 4] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
                rw [this]; simp
              · have e5 : b 5 = 2 := by omega
                have : b = ![0, 0, 2, 0, 0, 2] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
                rw [this]; simp
              · have e5 : b 5 = 0 := by omega
                have : b = ![0, 0, 3, 0, 0, 0] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
                rw [this]; simp
            · have e2c : b 2 = 0 ∨ b 2 = 1 := by omega
              rcases e2c with e2 | e2
              · have e5 : b 5 = 3 := by omega
                have : b = ![0, 1, 0, 0, 0, 3] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
                rw [this]; simp
              · have e5 : b 5 = 1 := by omega
                have : b = ![0, 1, 1, 0, 0, 1] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
                rw [this]; simp
            · have e2 : b 2 = 0 := by omega
              have e5 : b 5 = 0 := by omega
              have : b = ![0, 2, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
              rw [this]; simp
          · have e1 : b 1 = 0 := by omega
            have e2 : b 2 = 0 := by omega
            have e5 : b 5 = 0 := by omega
            have : b = ![1, 0, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
            rw [this]; simp
        · have hrest : 6 * b 0 + 3 * b 1 + 2 * b 2 + b 5 = 3 := by omega
          have e0 : b 0 = 0 := by omega
          have e1c : b 1 = 0 ∨ b 1 = 1 := by omega
          rcases e1c with e1 | e1
          · have e2c : b 2 = 0 ∨ b 2 = 1 := by omega
            rcases e2c with e2 | e2
            · have e5 : b 5 = 3 := by omega
              have : b = ![0, 0, 0, 2, 0, 3] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
              rw [this]; simp
            · have e5 : b 5 = 1 := by omega
              have : b = ![0, 0, 1, 2, 0, 1] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
              rw [this]; simp
          · have e2 : b 2 = 0 := by omega
            have e5 : b 5 = 0 := by omega
            have : b = ![0, 1, 0, 2, 0, 0] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
            rw [this]; simp
        · have e0 : b 0 = 0 := by omega
          have e1 : b 1 = 0 := by omega
          have e2 : b 2 = 0 := by omega
          have e5 : b 5 = 0 := by omega
          have : b = ![0, 0, 0, 4, 0, 0] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
          rw [this]; simp
      · have e0 : b 0 = 0 := by omega
        have e1 : b 1 = 0 := by omega
        have e2 : b 2 = 0 := by omega
        have e3 : b 3 = 0 := by omega
        have e5 : b 5 = 0 := by omega
        have : b = ![0, 0, 0, 0, 5, 0] := by ext i; fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]
        rw [this]; simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨fun i => by fin_cases i <;> decide, by simp [Matrix.cons_val] <;> norm_num⟩
  have hnd : L.Nodup := by decide +kernel
  rw [egyptCount, hS, List.toFinset_card_of_nodup hnd]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_96334.main := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]
  change [egyptCount 1, egyptCount 2, egyptCount 3, egyptCount 4, egyptCount 5, egyptCount 6] =
    [1, 2, 3, 5, 6, 13]
  rw [egyptCount_1, egyptCount_2, egyptCount_3, egyptCount_4, egyptCount_5, egyptCount_6]
