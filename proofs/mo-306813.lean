import OMAStatements.S_mo_306813

/-!
# Proof of the adjoint *-automorphism action of the unitary group

For each unitary `u ∈ unitary A`, `u * star u = 1` and `star u * u = 1` imply that
`x ↦ u * x * star u` is a bijective `R`-*-algebra endomorphism with inverse
`x ↦ star u * x * u = Ad u⁻¹ x`. The homomorphism laws follow from associativity and
`star_mul`, and `Ad u = refl` holds iff `u` commutes with every `x : A`, i.e.,
`(u : A) ∈ Subalgebra.center R A`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  let Ad : unitary A → (A ≃⋆ₐ[R] A) := fun u =>
    { toFun := fun x => (u : A) * x * star (u : A)
      invFun := fun x => star (u : A) * x * (u : A)
      left_inv := fun x => by
        calc
          star (u : A) * ((u : A) * x * star (u : A)) * (u : A)
            = (star (u : A) * (u : A)) * x * (star (u : A) * (u : A)) := by simp only [mul_assoc]
          _ = 1 * x * 1 := by rw [Unitary.coe_star_mul_self]
          _ = x := by rw [one_mul, mul_one]
      right_inv := fun x => by
        calc
          (u : A) * (star (u : A) * x * (u : A)) * star (u : A)
            = ((u : A) * star (u : A)) * x * ((u : A) * star (u : A)) := by simp only [mul_assoc]
          _ = 1 * x * 1 := by rw [u.2.2]
          _ = x := by rw [one_mul, mul_one]
      map_mul' := fun x y => by
        calc
          (u : A) * (x * y) * star (u : A)
            = (u : A) * x * 1 * y * star (u : A) := by simp only [mul_one, mul_assoc]
          _ = (u : A) * x * (star (u : A) * (u : A)) * y * star (u : A) := by
              rw [u.2.1]
          _ = ((u : A) * x * star (u : A)) * ((u : A) * y * star (u : A)) := by
              simp only [mul_assoc]
      map_add' := fun x y => by rw [mul_add, add_mul]
      map_smul' := fun r x => by rw [mul_smul_comm, smul_mul_assoc]
      map_star' := fun x => by
        simp only [star_mul, star_star, mul_assoc] }
  refine ⟨Ad, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · ext x
    change (1 : A) * x * star (1 : A) = x
    rw [star_one, one_mul, mul_one]
  · intro u v x
    change ((u : A) * (v : A)) * x * star ((u : A) * (v : A)) =
      (u : A) * ((v : A) * x * star (v : A)) * star (u : A)
    rw [star_mul]
    simp only [mul_assoc]
  · intro u
    ext x
    change star (u : A) * x * (u : A) = ((u⁻¹ : unitary A) : A) * x * star ((u⁻¹ : unitary A) : A)
    have hinv : ((u⁻¹ : unitary A) : A) = star (u : A) := rfl
    rw [hinv, star_star]
  · intro u
    rw [Subalgebra.mem_center_iff]
    constructor
    · intro h x
      have hx : (u : A) * x * star (u : A) = x := by
        have := congrArg (fun f : A ≃⋆ₐ[R] A => f x) h
        exact this
      have h1 := congrArg (· * (u : A)) hx
      rw [mul_assoc ((u : A) * x), u.2.1, mul_one] at h1
      exact h1.symm
    · intro h
      ext x
      change (u : A) * x * star (u : A) = x
      rw [← h x, mul_assoc, u.2.2, mul_one]
