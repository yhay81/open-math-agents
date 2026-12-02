import OMAStatements.S_arxiv_2512_24346

namespace DP10Comp

def hh (b : ℕ) : ℚ := (-1 : ℚ) ^ (b - 1) / (b.factorial : ℚ)

def consC {n b : ℕ} (hb : b ≤ n) (c : Composition (n - b)) : Composition (n + 1) :=
  ⟨(b + 1) :: c.blocks, by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact c.blocks_pos hx, by
    simp only [List.sum_cons, c.blocks_sum]
    omega⟩

theorem rec_sum (G : List ℕ → ℚ) (n : ℕ) :
    ∑ c : Composition (n + 1), G c.blocks =
      ∑ b ∈ Finset.range (n + 1), ∑ c : Composition (n - b), G ((b + 1) :: c.blocks) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun x hx => consC (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)) x.2)
    ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · rintro ⟨b1, c1⟩ h1 ⟨b2, c2⟩ h2 he
    have := congrArg Composition.blocks he
    simp only [consC, List.cons.injEq, add_left_inj] at this
    obtain ⟨rfl, h⟩ := this
    have : c1 = c2 := Composition.ext h
    subst this
    rfl
  · intro c _
    have hne : c.blocks ≠ [] := by
      intro h
      have := c.blocks_sum
      rw [h] at this
      simp at this
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have ha : 0 < a := c.blocks_pos (by rw [hl]; simp)
    have hsum : a + l.sum = n + 1 := by
      have := c.blocks_sum
      rw [hl] at this
      simpa using this
    refine ⟨⟨a - 1, ⟨l, fun hx => c.blocks_pos (by rw [hl]; exact List.mem_cons_of_mem _ hx),
      by omega⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]
      omega
    · apply Composition.ext
      simp only [consC, hl, List.cons.injEq, and_true]
      omega
  · intro x hx
    rfl

theorem prod_form (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum ∧
      (l.map hh).prod = (-1 : ℚ) ^ (l.sum - l.length) / ((l.map Nat.factorial).prod : ℚ) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : 0 < b := hl b (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨by simp; omega, ?_⟩
    simp only [List.map_cons, List.prod_cons, h2, List.sum_cons, List.length_cons, hh]
    have : b + l.sum - (l.length + 1) = (b - 1) + (l.sum - l.length) := by omega
    rw [this, pow_add]
    push_cast
    have : (b.factorial : ℚ) ≠ 0 := by positivity
    have : ((l.map Nat.factorial).prod : ℚ) ≠ 0 := by
      have : (l.map Nat.factorial).prod ≠ 0 := by
        rw [Ne, List.prod_eq_zero_iff]
        simp [Nat.factorial_ne_zero]
      exact_mod_cast this
    field_simp

theorem alt_identity (n : ℕ) :
    ∑ b ∈ Finset.range (n + 1), hh (b + 1) * (1 / ((n - b).factorial : ℚ)) =
      1 / ((n + 1).factorial : ℚ) := by
  have key := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  rw [Finset.sum_range_succ'] at key
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at key
  have key2 : ∑ b ∈ Finset.range (n + 1), ((-1 : ℚ) ^ b * ((n + 1).choose (b + 1) : ℚ)) = 1 := by
    have : ∑ b ∈ Finset.range (n + 1), ((-1 : ℤ) ^ b * ((n + 1).choose (b + 1) : ℤ)) = 1 := by
      have e : ∀ b, (-1 : ℤ) ^ (b + 1) * ((n + 1).choose (b + 1) : ℤ) =
          -((-1 : ℤ) ^ b * ((n + 1).choose (b + 1) : ℤ)) := by intro b; ring
      simp only [e, Finset.sum_neg_distrib] at key
      linarith
    exact_mod_cast this
  have hf : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  have e1 : 1 / ((n + 1).factorial : ℚ) =
      (∑ b ∈ Finset.range (n + 1), ((-1 : ℚ) ^ b * ((n + 1).choose (b + 1) : ℚ))) /
        ((n + 1).factorial : ℚ) := by rw [key2]
  rw [e1, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hc := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := b + 1) (by omega)
  have e : n + 1 - (b + 1) = n - b := by omega
  rw [e] at hc
  have hc' : ((n + 1).choose (b + 1) : ℚ) * ((b + 1).factorial : ℚ) * ((n - b).factorial : ℚ) =
      ((n + 1).factorial : ℚ) := by exact_mod_cast hc
  simp only [hh, Nat.add_sub_cancel]
  have : ((b + 1).factorial : ℚ) ≠ 0 := by positivity
  have : ((n - b).factorial : ℚ) ≠ 0 := by positivity
  have : ((n + 1).choose (b + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [← hc']
  field_simp

theorem total (n : ℕ) : ∑ c : Composition n, (c.blocks.map hh).prod = 1 / (n.factorial : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Composition.ext
        have h := c.blocks_sum
        cases hc : c.blocks with
        | nil => simp [Composition.ones]
        | cons a l =>
          exfalso
          have ha := c.blocks_pos (show a ∈ c.blocks by rw [hc]; simp)
          rw [hc] at h
          simp at h
          omega
      rw [this]
      simp [Composition.ones]
    | succ n =>
      rw [rec_sum (fun l => (l.map hh).prod) n, ← alt_identity n]
      apply Finset.sum_congr rfl
      intro b hb
      have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp only [List.map_cons, List.prod_cons]
      rw [← Finset.mul_sum, ih (n - b) (by omega)]

end DP10Comp

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := by
  intro m hm
  rw [← DP10Comp.total m]
  apply Finset.sum_congr rfl
  intro c _
  have := (DP10Comp.prod_form c.blocks (fun x hx => c.blocks_pos hx)).2
  rw [this, c.blocks_sum]
