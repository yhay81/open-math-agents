import OMAStatements.S_mo_347668
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open OMA.S_mo_347668

theorem OMA.solution : type_of% @OMA.S_mo_347668.main := by
  refine ⟨?_, ?_⟩
  · intro V M _ _
    refine ⟨{
      toFun := fun μ =>
        { toFun := fun v x => μ x v
          map_add' := fun v w => by
            funext x
            exact (μ x).map_add v w
          map_smul' := fun c v => by
            funext x
            exact (μ x).map_smul c v }
      invFun := fun f x =>
        { toFun := fun v => f v x
          map_add' := fun v w => congrFun (f.map_add v w) x
          map_smul' := fun c v => congrFun (f.map_smul c v) x }
      left_inv := fun μ => by
        funext x
        ext v
        rfl
      right_inv := fun f => by
        ext v x
        rfl }⟩
  · intro u v q p δq δp
    refine ⟨?_, ⟨rfl, ?_⟩, ?_⟩
    · simp only [angMomComoment, angMomGradQ, angMomGradP, dot, cross,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · ext i
      fin_cases i <;> simp [angMomGradQ, cross] <;> ring
    · simp only [poissonBracket, angMomGradQ, angMomGradP, angMomComoment, dot, cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
