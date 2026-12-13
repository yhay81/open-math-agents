import OMAStatements.S_mo_345287
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro hinj
  let u1 : ℂˣ := 1
  let um1 : ℂˣ := -1
  have hu_ne : u1 ≠ um1 := by
    intro h
    have hval : (1 : ℂ) = -1 := congrArg Units.val h
    have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re hval
    exact ne_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one) hre
  let l1 : ℂˣ →₀ ℤ := Finsupp.single u1 1
  let lm1 : ℂˣ →₀ ℤ := Finsupp.single um1 1
  have hcc : OMA.S_mo_345287.ccMap l1 = OMA.S_mo_345287.ccMap lm1 := by
    simp [OMA.S_mo_345287.ccMap, l1, lm1]
  have heq : l1 = lm1 := hinj hcc
  have heval := congrArg (fun f : ℂˣ →₀ ℤ => f u1) heq
  simp [l1, lm1, hu_ne.symm] at heval
