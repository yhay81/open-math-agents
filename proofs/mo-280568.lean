import OMAStatements.S_mo_280568

-- Problem: Mirabolic congruence subgroup K(I) in GL_{n+1}(R) (MathOverflow 280568)
-- Upstream: statements/mo-280568.lean (OMA.S_mo_280568.main)
-- Credit: @yhay81

namespace OMA.P_mo_280568

private lemma mul_last_row_sub {R : Type} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    (A * B) (Fin.last n) j - B (Fin.last n) j =
      ∑ k : Fin (n + 1), (A (Fin.last n) k - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k) * B k j := by
  have h1 : B (Fin.last n) j =
      ∑ k : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k * B k j := by
    have := congrFun (congrFun (Matrix.one_mul B) (Fin.last n)) j
    simpa [Matrix.mul_apply] using this.symm
  rw [Matrix.mul_apply, h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end OMA.P_mo_280568

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  refine ⟨{
    carrier := {A | ∀ j : Fin (n + 1),
      A.val (Fin.last n) j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j ∈ I}
    one_mem' := fun j => by
      change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j - _ ∈ I
      rw [sub_self]
      exact I.zero_mem
    mul_mem' := fun {A B} hA hB j => by
      have hsum : (A.val * B.val) (Fin.last n) j - B.val (Fin.last n) j ∈ I := by
        rw [OMA.P_mo_280568.mul_last_row_sub A.val B.val j]
        exact I.sum_mem fun k _ => I.mul_mem_right (B.val k j) (hA k)
      have htot := I.add_mem hsum (hB j)
      simpa [sub_add_sub_cancel] using htot
    inv_mem' := fun {A} hA j => by
      have hmul : A.val * A⁻¹.val = 1 := by
        simpa using congrArg Units.val (mul_inv_cancel A)
      have hsum : (A.val * A⁻¹.val) (Fin.last n) j - A⁻¹.val (Fin.last n) j ∈ I := by
        rw [OMA.P_mo_280568.mul_last_row_sub A.val A⁻¹.val j]
        exact I.sum_mem fun k _ => I.mul_mem_right (A⁻¹.val k j) (hA k)
      rw [hmul] at hsum
      have hneg := I.neg_mem hsum
      simpa [neg_sub] using hneg
  }, fun _ => Iff.rfl⟩
