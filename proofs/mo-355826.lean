import OMAStatements.S_mo_355826
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  intro n R1 R2 Ric T hR1 hR2
  have h1 : ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p =
      ∑ p : Fin n, ∑ k : Fin n, Ric p k * T k p := by
    calc
      ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p
          = ∑ k : Fin n, ∑ j : Fin n, ∑ p : Fin n, R1 j k p j * T k p := Finset.sum_comm
      _ = ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, R1 j k p j * T k p := by
            apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      _ = ∑ k : Fin n, ∑ p : Fin n, (∑ j : Fin n, R1 j k p j) * T k p := by
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro p _
            exact (Finset.sum_mul _ _ _).symm
      _ = ∑ k : Fin n, ∑ p : Fin n, Ric p k * T k p := by
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro p _
            rw [hR1 k p]
      _ = ∑ p : Fin n, ∑ k : Fin n, Ric p k * T k p := Finset.sum_comm
  have h2 : ∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j =
      ∑ j : Fin n, ∑ q : Fin n, Ric j q * T q j := by
    calc
      ∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j
          = ∑ j : Fin n, ∑ q : Fin n, ∑ k : Fin n, R2 j k k q * T q j := by
            apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
      _ = ∑ j : Fin n, ∑ q : Fin n, (∑ k : Fin n, R2 j k k q) * T q j := by
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro q _
            exact (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin n, ∑ q : Fin n, Ric j q * T q j := by
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro q _
            rw [hR2 j q]
  rw [h1, h2, sub_self]
