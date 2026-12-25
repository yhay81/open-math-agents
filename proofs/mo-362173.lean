import OMAStatements.S_mo_362173
import Mathlib

open OMA.S_mo_362173

private lemma U_mul (p : ℕ) (a b c x y z : ZMod p) (i j : Fin 3) :
    (U a b c * U x y z) i j =
      U (a + x) (b + y) (c + z + a * y) i j := by
  have hU : ∀ (u v w : ZMod p) (r s : Fin 3),
      U u v w r s = match r, s with
        | 0, 0 => 1 | 0, 1 => u | 0, 2 => w
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => v
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
    intro u v w r s
    fin_cases r <;> fin_cases s <;> rfl
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hU]
  fin_cases i <;> fin_cases j <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  have h00 : ∀ u v w : ZMod p, U u v w 0 0 = 1 := fun _ _ _ => rfl
  have h01 : ∀ u v w : ZMod p, U u v w 0 1 = u := fun _ _ _ => rfl
  have h02 : ∀ u v w : ZMod p, U u v w 0 2 = w := fun _ _ _ => rfl
  have h10 : ∀ u v w : ZMod p, U u v w 1 0 = 0 := fun _ _ _ => rfl
  have h11 : ∀ u v w : ZMod p, U u v w 1 1 = 1 := fun _ _ _ => rfl
  have h12 : ∀ u v w : ZMod p, U u v w 1 2 = v := fun _ _ _ => rfl
  have h20 : ∀ u v w : ZMod p, U u v w 2 0 = 0 := fun _ _ _ => rfl
  have h21 : ∀ u v w : ZMod p, U u v w 2 1 = 0 := fun _ _ _ => rfl
  have h22 : ∀ u v w : ZMod p, U u v w 2 2 = 1 := fun _ _ _ => rfl
  constructor
  · intro h
    have he := congr_arg (fun M => M 0 2) h
    rw [U_mul, U_mul, h02, h02, add_comm z c] at he
    exact add_left_cancel he
  · intro h
    ext i j
    rw [U_mul, U_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        h00, h01, h02, h10, h11, h12, h20, h21, h22]
    · rw [add_comm a x]
    · rw [h, add_comm c z]
    · rw [add_comm b y]
