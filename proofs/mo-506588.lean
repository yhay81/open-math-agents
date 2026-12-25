import OMAStatements.S_mo_506588
import Mathlib

open OMA.S_mo_506588

theorem OMA.solution : type_of% @OMA.S_mo_506588.main := by
  constructor
  · intro X Y hX hY h0
    constructor
    · intro h; exact h 1
    · intro h1 n
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 => exact ⟨(hX (n + 2) (by omega)).some.trans (hY (n + 2) (by omega)).some.symm⟩
  · intro k hk
    let X : HomotopyProfile := ⟨fun _ => PUnit.{1}⟩
    let Y : HomotopyProfile := ⟨fun n => if n ≤ k then PUnit.{1} else Bool⟩
    refine ⟨X, Y, ?_, ?_⟩
    · intro n
      unfold truncProfile
      by_cases hnk : n ≤ k
      · simp [X, Y, hnk]
      · simp [X, Y, hnk]
    · refine ⟨fun e => ?_⟩
      have hY : Y.pi (k + 1) = Bool := by simp [Y]
      have e' : PUnit.{1} ≃ Bool := e.trans (Equiv.cast hY)
      have h : e'.symm true = e'.symm false := Subsingleton.elim _ _
      exact Bool.noConfusion (e'.symm.injective h)
