import OMAStatements.S_mo_466157
import Mathlib.RingTheory.Ideal.Quotient.Operations

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  refine ⟨fun R _ n A => Matrix.isUnit_iff_isUnit_det A, fun R _ I n => ?_⟩
  let φ : Matrix.GeneralLinearGroup (Fin n) R →*
      Matrix.GeneralLinearGroup (Fin n) (R ⧸ I) :=
    Units.map (RingHom.mapMatrix (Ideal.Quotient.mk I)).toMonoidHom
  refine ⟨φ.ker, MonoidHom.normal_ker φ, fun X => ?_⟩
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i j
    have hij := congrFun (congrFun
      (congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I) =>
        (u : Matrix (Fin n) (Fin n) (R ⧸ I))) h) i) j
    change Ideal.Quotient.mk I ((X : Matrix (Fin n) (Fin n) R) i j) =
      (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j at hij
    have h1 : (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j =
        Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) i j) := by
      by_cases h' : i = j
      · subst h'; simp
      · simp [Matrix.one_apply_ne h']
    rw [h1] at hij
    exact Ideal.Quotient.eq.mp hij
  · intro h
    apply Units.ext
    ext i j
    change Ideal.Quotient.mk I ((X : Matrix (Fin n) (Fin n) R) i j) =
      (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j
    have h1 : (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j =
        Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) i j) := by
      by_cases h' : i = j
      · subst h'; simp
      · simp [Matrix.one_apply_ne h']
    rw [h1]
    exact Ideal.Quotient.eq.mpr (h i j)
