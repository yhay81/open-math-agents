import OMAStatements.S_mo_57701

open OMA.S_mo_57701

private lemma ι_mul_comm_neg {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  have hsq : (ExteriorAlgebra.ι R (x + y)) * (ExteriorAlgebra.ι R (x + y)) = 0 :=
    ExteriorAlgebra.ι_sq_zero (x + y)
  have hsum : ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y +
      ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x = 0 := by
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero x,
      ExteriorAlgebra.ι_sq_zero y, zero_add, add_zero] at hsq
    exact hsq
  exact eq_neg_of_add_eq_zero_left hsum

private lemma ι_mul_wedgeList {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : M) (ys : List M) :
    ExteriorAlgebra.ι R x * wedgeList R ys =
      (-1 : R) ^ ys.length • (wedgeList R ys * ExteriorAlgebra.ι R x) := by
  induction ys with
  | nil =>
    simp [wedgeList]
  | cons y ys ih =>
    simp only [wedgeList, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    calc
      ExteriorAlgebra.ι R x * (ExteriorAlgebra.ι R y * (ys.map (ExteriorAlgebra.ι R)).prod)
          = (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) *
              (ys.map (ExteriorAlgebra.ι R)).prod := (mul_assoc _ _ _).symm
      _ = (-(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x)) *
              (ys.map (ExteriorAlgebra.ι R)).prod := by rw [ι_mul_comm_neg x y]
      _ = -(ExteriorAlgebra.ι R y *
              (ExteriorAlgebra.ι R x * (ys.map (ExteriorAlgebra.ι R)).prod)) := by
            rw [neg_mul, mul_assoc]
      _ = -(ExteriorAlgebra.ι R y *
              ((-1 : R) ^ ys.length • ((ys.map (ExteriorAlgebra.ι R)).prod *
                ExteriorAlgebra.ι R x))) := by rw [ih]
      _ = (-1 : R) ^ (ys.length + 1) •
              ((ExteriorAlgebra.ι R y * (ys.map (ExteriorAlgebra.ι R)).prod) *
                ExteriorAlgebra.ι R x) := by
            rw [mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_57701.main := by
  intro R M _ _ _
  refine ⟨ι_mul_comm_neg, ?_⟩
  intro xs ys
  induction xs with
  | nil =>
    simp [wedgeList]
  | cons x xs ih =>
    simp only [wedgeList, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    have hstep := ι_mul_wedgeList (R := R) x ys
    simp only [wedgeList] at hstep
    calc
      (ExteriorAlgebra.ι R x * (xs.map (ExteriorAlgebra.ι R)).prod) *
          (ys.map (ExteriorAlgebra.ι R)).prod
          = ExteriorAlgebra.ι R x *
              ((xs.map (ExteriorAlgebra.ι R)).prod * (ys.map (ExteriorAlgebra.ι R)).prod) :=
            mul_assoc _ _ _
      _ = ExteriorAlgebra.ι R x *
              ((-1 : R) ^ (xs.length * ys.length) •
                ((ys.map (ExteriorAlgebra.ι R)).prod * (xs.map (ExteriorAlgebra.ι R)).prod)) := by
            rw [ih]
      _ = (-1 : R) ^ (xs.length * ys.length) •
              ((ExteriorAlgebra.ι R x * (ys.map (ExteriorAlgebra.ι R)).prod) *
                (xs.map (ExteriorAlgebra.ι R)).prod) := by
            rw [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (xs.length * ys.length) •
              (((-1 : R) ^ ys.length •
                ((ys.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R x)) *
                (xs.map (ExteriorAlgebra.ι R)).prod) := by
            rw [hstep]
      _ = (-1 : R) ^ ((xs.length + 1) * ys.length) •
              ((ys.map (ExteriorAlgebra.ι R)).prod *
                (ExteriorAlgebra.ι R x * (xs.map (ExteriorAlgebra.ι R)).prod)) := by
            rw [smul_mul_assoc, smul_smul, ← pow_add, Nat.add_mul, one_mul, mul_assoc]
