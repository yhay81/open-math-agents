import OMAStatements.S_mo_110923

open OMA.S_mo_110923

theorem OMA.solution : type_of% @OMA.S_mo_110923.main := by
  intro k _ p q r p2 q2 r2
  have hinv : ∀ x y z : k, (hg k x y z)⁻¹ = !![1, -x, x * y - z; 0, 1, -y; 0, 0, 1] := by
    intro x y z
    have hmul : !![1, -x, x * y - z; 0, 1, -y; 0, 0, 1] * hg k x y z = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hg, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hmul' : hg k x y z * !![1, -x, x * y - z; 0, 1, -y; 0, 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hg, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    exact Matrix.inv_eq_left_inv hmul
  have heq_form : ∀ x y z a b c : k,
      ev k p q r ((hg k x y z)⁻¹ * hn k a b c * hg k x y z) =
        p * a + q * b + r * (a * y - x * b + c) := by
    intro x y z a b c
    rw [hinv x y z]
    simp only [ev, hn, hg, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hev_lhs : ∀ a b c : k, ev k p2 q2 r2 (hn k a b c) = p2 * a + q2 * b + r2 * c := by
    intro a b c; simp [ev, hn]
  constructor
  · rintro ⟨x, y, z, h⟩
    have h1 := h 1 0 0
    have h2 := h 0 1 0
    have h3 := h 0 0 1
    simp only [hev_lhs, heq_form, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h1 h2 h3
    refine ⟨by simpa using h3, fun hr => ?_⟩
    subst hr
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨rfl, hpq⟩
    by_cases hr : r2 = 0
    · obtain ⟨rfl, rfl⟩ := hpq hr
      refine ⟨0, 0, 0, fun a b c => ?_⟩
      simp [hev_lhs, heq_form]
    · refine ⟨(q - q2) / r2, (p2 - p) / r2, 0, fun a b c => ?_⟩
      rw [hev_lhs, heq_form]
      field_simp
      ring
