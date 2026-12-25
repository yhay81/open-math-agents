import OMAStatements.S_wp_square_packing_in_a_square
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hb, hsep⟩
    by_contra hlt
    push Not at hlt
    have ha1 : a - 1 < 3 := by linarith
    let box : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨min 2 ⌊(p i).1⌋₊, by omega⟩, ⟨min 2 ⌊(p i).2⌋₊, by omega⟩)
    have hcard : Fintype.card (Fin 3 × Fin 3) < Fintype.card (Fin 12) := by decide
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    have hfx : min 2 ⌊(p i).1⌋₊ = min 2 ⌊(p j).1⌋₊ := congrArg (fun q => q.1.val) heq
    have hfy : min 2 ⌊(p i).2⌋₊ = min 2 ⌊(p j).2⌋₊ := congrArg (fun q => q.2.val) heq
    have hcoord : ∀ x y : ℝ, 0 ≤ x → x + 1 ≤ a → 0 ≤ y → y + 1 ≤ a →
        min 2 ⌊x⌋₊ = min 2 ⌊y⌋₊ → |x - y| < 1 := by
      intro x y hx0 hxa hy0 hya hmin
      have hx3 : x < 3 := by linarith
      have hy3 : y < 3 := by linarith
      have hxfl : ⌊x⌋₊ ≤ 2 := by
        have : ⌊x⌋₊ < 3 := (Nat.floor_lt hx0).mpr hx3
        omega
      have hyfl : ⌊y⌋₊ ≤ 2 := by
        have : ⌊y⌋₊ < 3 := (Nat.floor_lt hy0).mpr hy3
        omega
      have hfeq : ⌊x⌋₊ = ⌊y⌋₊ := by
        simpa [Nat.min_eq_right hxfl, Nat.min_eq_right hyfl] using hmin
      have hx1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have hx2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hy1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      have hy2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      rw [hfeq] at hx1 hx2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdx : |(p i).1 - (p j).1| < 1 :=
      hcoord _ _ (hb i).1 (hb i).2.1 (hb j).1 (hb j).2.1 hfx
    have hdy : |(p i).2 - (p j).2| < 1 :=
      hcoord _ _ (hb i).2.2.1 (hb i).2.2.2 (hb j).2.2.1 (hb j).2.2.2 hfy
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => (((i.val % 4 : ℕ) : ℝ), ((i.val / 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have hm : i.val % 4 ≤ 3 := by omega
      have hd : i.val / 4 ≤ 2 := by omega
      have hmR : ((i.val % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hm
      have hdR : ((i.val / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hd
      exact ⟨by positivity, by linarith, by positivity, by linarith⟩
    · intro i j hij
      by_cases h1 : i.val % 4 = j.val % 4
      · right
        have hd : i.val / 4 + 1 ≤ j.val / 4 ∨ j.val / 4 + 1 ≤ i.val / 4 := by
          have : i.val / 4 ≠ j.val / 4 := fun h2 => hij (Fin.ext (by omega))
          omega
        rcases hd with h | h
        · have hR : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ ((j.val / 4 : ℕ) : ℝ) := by exact_mod_cast h
          exact le_abs.mpr (Or.inr (by linarith))
        · have hR : ((j.val / 4 : ℕ) : ℝ) + 1 ≤ ((i.val / 4 : ℕ) : ℝ) := by exact_mod_cast h
          exact le_abs.mpr (Or.inl (by linarith))
      · left
        have hm : i.val % 4 + 1 ≤ j.val % 4 ∨ j.val % 4 + 1 ≤ i.val % 4 := by omega
        rcases hm with h | h
        · have hR : ((i.val % 4 : ℕ) : ℝ) + 1 ≤ ((j.val % 4 : ℕ) : ℝ) := by exact_mod_cast h
          exact le_abs.mpr (Or.inr (by linarith))
        · have hR : ((j.val % 4 : ℕ) : ℝ) + 1 ≤ ((i.val % 4 : ℕ) : ℝ) := by exact_mod_cast h
          exact le_abs.mpr (Or.inl (by linarith))
