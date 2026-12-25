import OMAStatements.S_mo_364695

theorem OMA.solution : type_of% @OMA.S_mo_364695.main := by
  intro g n e hg hn he
  have hterm_pos : ∀ x ∈ e, (1 : ℤ) ≤ (n : ℤ) - ((n / x : ℕ) : ℤ) := by
    intro x hx
    obtain ⟨hx2, hxdvd⟩ := he x hx
    have hlt : n / x < n := Nat.div_lt_self (by omega) (by omega)
    omega
  have hsum_nn : 0 ≤ (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum := by
    refine List.sum_nonneg ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    linarith [hterm_pos x hx]
  have hsum_eq_zero : (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 ↔ e = [] := by
    constructor
    · intro h0
      cases e with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons, List.sum_cons] at h0
        have hx_pos := hterm_pos x (by simp)
        have hxs_nn : 0 ≤ (xs.map (fun y : ℕ => (n : ℤ) - ((n / y : ℕ) : ℤ))).sum := by
          refine List.sum_nonneg ?_
          intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          linarith [hterm_pos y (by simp [hy])]
        linarith
    · rintro rfl; simp
  have hlhs_nn : 0 ≤ ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) :=
    mul_nonneg (by omega) (by omega)
  constructor
  · intro heq
    have htot : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) +
        (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 := by linarith
    have hs0 : (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 := by linarith
    have hm0 : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) = 0 := by linarith
    refine ⟨hsum_eq_zero.mp hs0, ?_⟩
    rcases mul_eq_zero.mp hm0 with h1 | h2
    · right; omega
    · left; omega
  · rintro ⟨rfl, hgn⟩
    simp only [List.map_nil, List.sum_nil, add_zero]
    rcases hgn with rfl | rfl <;> ring
