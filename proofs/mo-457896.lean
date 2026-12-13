import OMAStatements.S_mo_457896
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Star.Unitary

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  have h1 : star (u : A) * (u : A) = 1 := u.prop.1
  have h2 : (u : A) * star (u : A) = 1 := u.prop.2
  refine ⟨
    { toFun := fun x => (u : A) * x * star (u : A)
      invFun := fun x => star (u : A) * x * (u : A)
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]
      map_mul' := fun x y => by
        rw [show ((u : A) * x * star (u : A)) * ((u : A) * y * star (u : A)) =
            (u : A) * x * ((star (u : A) * (u : A)) * y) * star (u : A) by simp only [mul_assoc],
          h1, one_mul]
        simp only [mul_assoc]
      map_add' := fun x y => by
        rw [mul_add, add_mul]
      map_star' := fun x => by
        rw [star_mul, star_mul, star_star, mul_assoc] },
    fun _ => rfl, fun _ => rfl⟩
