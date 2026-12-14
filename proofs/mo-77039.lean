import OMAStatements.S_mo_77039
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_77039

theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  constructor
  · intro G _ h2 x y
    have hinv : ∀ z : G, z⁻¹ = z := fun z => eq_inv_of_mul_eq_one_left (h2 z) |>.symm
    calc
      x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  · intro A _ h2
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    let _ : SMul (ZMod 2) A := ⟨fun c a => if c = 0 then 0 else a⟩
    have h0 : ∀ a : A, (0 : ZMod 2) • a = 0 := fun _ => rfl
    have h1 : ∀ a : A, (1 : ZMod 2) • a = a := fun _ => by
      change (if (1 : ZMod 2) = 0 then 0 else _) = _
      simp
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    refine ⟨{
      one_smul := h1
      mul_smul := fun r s a => by
        rcases hcases r with rfl | rfl <;> rcases hcases s with rfl | rfl <;> simp [h0, h1]
      smul_zero := fun r => by
        rcases hcases r with rfl | rfl <;> simp [h0, h1]
      smul_add := fun r a b => by
        rcases hcases r with rfl | rfl <;> simp [h0, h1]
      add_smul := fun r s a => by
        rcases hcases r with rfl | rfl <;> rcases hcases s with rfl | rfl <;> simp [h0, h1, h11, h2 a]
      zero_smul := h0
    }⟩
