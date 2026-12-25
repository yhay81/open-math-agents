import OMAStatements.S_mo_65466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65466.main := by
  have hprod : ∀ {n : ℕ} (L : List (Equiv.Perm (Fin n))),
      (∀ σ ∈ L, σ.IsSwap) → Equiv.Perm.sign L.prod = (-1 : ℤˣ) ^ L.length := by
    intro n L hL
    induction L with
    | nil => simp
    | cons σ L ih =>
      rw [List.prod_cons, map_mul, List.length_cons, pow_succ']
      rw [Equiv.Perm.IsSwap.sign_eq (hL σ (List.mem_cons_self))]
      rw [ih (fun τ hτ ↦ hL τ (List.mem_cons_of_mem σ hτ))]
  refine ⟨fun σ hσ ↦ hσ.sign_eq, hprod, ?_, ?_, fun n hn ↦ by omega⟩
  · intro n L hL h1
    have hsign := hprod L hL
    rw [h1, map_one] at hsign
    by_contra hodd
    have hodd' : Odd L.length := Nat.not_even_iff_odd.mp hodd
    rw [hodd'.neg_one_pow] at hsign
    exact absurd hsign (by decide)
  · intro n g m hrh
    refine ⟨by omega, ⟨n + g - 1, by omega⟩⟩
