import OMAStatements.S_mo_484782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hmul : Equiv.swap i.castSucc (Fin.last n) = Equiv.swap j.castSucc (Fin.last n) :=
      mul_right_cancel hij
    have h := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) hmul
    simp only [Equiv.swap_apply_right] at h
    exact Fin.castSucc_injective n h
  · intro i
    constructor
    · intro h
      have h1 : Equiv.swap i.castSucc (Fin.last n) = 1 :=
        mul_right_cancel (h.trans (one_mul g).symm)
      have h2 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) h1
      simp only [Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at h2
      exact Fin.castSucc_ne_last i h2
    · simp only [OMA.S_mo_484782.neighbor, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  · simp only [OMA.S_mo_484782.lap, OMA.S_mo_484782.parity, OMA.S_mo_484782.neighbor]
    have hterm : ∀ i : Fin n,
        (Equiv.Perm.sign g : ℤ) - (Equiv.Perm.sign (Equiv.swap i.castSucc (Fin.last n) * g) : ℤ) =
          2 * (Equiv.Perm.sign g : ℤ) := by
      intro i
      rw [map_mul, Equiv.Perm.sign_swap (Fin.castSucc_ne_last i)]
      simp only [Units.val_mul, Units.val_neg, Units.val_one]
      ring
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
