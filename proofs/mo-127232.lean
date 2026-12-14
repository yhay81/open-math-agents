import OMAStatements.S_mo_127232

open OMA.S_mo_127232

theorem OMA.solution : type_of% @OMA.S_mo_127232.main := by
  intro n
  have hcomm : ∀ a b : Heis n,
      a * b * a⁻¹ * b⁻¹ =
        ⟨0, 0, ∑ i : Fin n, (a.x i * b.y i - a.y i * b.x i)⟩ := by
    intro ⟨ax, ay, az⟩ ⟨bx, by_, bz⟩
    change Heis.mk (((ax + bx) + (-ax)) + (-bx)) (((ay + by_) + (-ay)) + (-by_)) _ =
      Heis.mk 0 0 (∑ i : Fin n, (ax i * by_ i - ay i * bx i))
    congr 1
    · ext i; simp [add_assoc]
    · ext i; simp [add_assoc]
    · change az + bz + ∑ i, ax i * by_ i + (-az + ∑ i, ax i * ay i) +
        ∑ i, (ax i + bx i) * (-ay i) + (-bz + ∑ i, bx i * by_ i) +
        ∑ i, (ax i + bx i + -ax i) * (-by_ i) = ∑ i, (ax i * by_ i - ay i * bx i)
      have h1 : ∑ i : Fin n, (ax i + bx i) * (-ay i) =
          -(∑ i : Fin n, ax i * ay i) - ∑ i : Fin n, ay i * bx i := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : Fin n, (ax i + bx i + -ax i) * (-by_ i) =
          -(∑ i : Fin n, bx i * by_ i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h3 : ∑ i : Fin n, (ax i * by_ i - ay i * bx i) =
          (∑ i : Fin n, ax i * by_ i) - ∑ i : Fin n, ay i * bx i := by
        rw [Finset.sum_sub_distrib]
      rw [h1, h2, h3]
      ring
  have hcenter : ∀ a : Heis n, (∀ b : Heis n, a * b = b * a) ↔ a.x = 0 ∧ a.y = 0 := by
    intro ⟨ax, ay, az⟩
    constructor
    · intro h
      constructor
      · ext i
        have hi := congrArg Heis.z (h ⟨0, fun j => if j = i then 1 else 0, 0⟩)
        change az + 0 + ∑ j : Fin n, ax j * (if j = i then 1 else 0) =
          0 + az + ∑ j : Fin n, (0 : ℝ) * ay j at hi
        simp only [zero_mul, Finset.sum_const_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, zero_add] at hi
        exact add_left_cancel (hi.trans (add_zero az).symm)
      · ext i
        have hi := congrArg Heis.z (h ⟨fun j => if j = i then 1 else 0, 0, 0⟩)
        change az + 0 + ∑ j : Fin n, ax j * (0 : ℝ) =
          0 + az + ∑ j : Fin n, (if j = i then 1 else 0) * ay j at hi
        simp only [mul_zero, Finset.sum_const_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, zero_add] at hi
        exact (add_left_cancel ((add_zero az).trans hi)).symm
    · rintro ⟨hx, hy⟩ ⟨bx, by_, bz⟩
      subst hx; subst hy
      change Heis.mk (0 + bx) (0 + by_) (az + bz + ∑ i : Fin n, (0 : Fin n → ℝ) i * by_ i) =
        Heis.mk (bx + 0) (by_ + 0) (bz + az + ∑ i : Fin n, bx i * (0 : Fin n → ℝ) i)
      congr 1
      · simp
      · simp
      · simp [add_comm]
  refine ⟨hcomm, hcenter, ?_⟩
  intro a b c
  rw [hcomm a b]
  exact (hcenter _).mpr ⟨rfl, rfl⟩ c
