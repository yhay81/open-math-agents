import OMAStatements.S_mo_279495
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279495.main := by
  constructor
  · intro R _ p _ _ M _ _ τ hτ
    refine ⟨?_, ?_⟩
    · intro k
      induction k with
      | zero => intro a m; simp
      | succ k ih =>
        intro a m
        rw [Function.iterate_succ_apply', ih a m, hτ, ← pow_mul, ← pow_succ]
        congr 1
        exact (Function.iterate_succ_apply' τ k m).symm
    · refine ⟨{
        carrier := {m | τ m = 0}
        add_mem' := fun {a b} ha hb ↦ by change τ (a + b) = 0; rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero τ
        smul_mem' := fun r {a} ha ↦ by change τ (r • a) = 0; rw [hτ, ha, smul_zero] }, fun _ ↦ Iff.rfl⟩
  · intro A D _ _ φ deg t r h1 hmul ht n
    induction n with
    | zero => simpa [map_one] using h1
    | succ n ih =>
      rw [pow_succ, map_mul, hmul, ih, ht]; ring
