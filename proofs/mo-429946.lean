import OMAStatements.S_mo_429946
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations

open OMA.S_mo_429946

theorem OMA.solution : type_of% @OMA.S_mo_429946.main := by
  refine ⟨?_, ?_⟩
  · intro R σ _ B _ _ I _ φ
    have hpre : ∀ i : σ, ∃ b : B, Ideal.Quotient.mk I b = φ (MvPolynomial.X i) :=
      fun i => Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
    choose b hb using hpre
    refine ⟨MvPolynomial.aeval b, ?_⟩
    apply MvPolynomial.algHom_ext
    intro i
    simp [hb i]
  · intro R A B _ _ _ _ _ _ _ hRA hAB C _ _ I hI φ
    let φA : A →ₐ[R] C ⧸ I := φ.comp (IsScalarTower.toAlgHom R A B)
    obtain ⟨ψA, hψA⟩ := hRA C I hI φA
    let _ : Algebra A C := ψA.toRingHom.toAlgebra
    let φ' : B →ₐ[A] C ⧸ I :=
      { toRingHom := φ.toRingHom
        commutes' := fun a => (AlgHom.congr_fun hψA a).symm }
    obtain ⟨ψ', hψ'⟩ := hAB C I hI φ'
    let ψ : B →ₐ[R] C :=
      { toRingHom := ψ'.toRingHom
        commutes' := fun r => by
          change ψ' (algebraMap R B r) = algebraMap R C r
          rw [IsScalarTower.algebraMap_apply R A B r, ψ'.commutes]
          exact ψA.commutes r }
    refine ⟨ψ, ?_⟩
    ext b
    exact AlgHom.congr_fun hψ' b
