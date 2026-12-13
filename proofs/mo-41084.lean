import OMAStatements.S_mo_41084
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

open OMA.S_mo_41084 Polynomial

private lemma isPrime_span_X_sub_C {k : Type} [Field k] (c : k) :
    (Ideal.span ({Polynomial.X - Polynomial.C c} : Set (Polynomial k))).IsPrime := by
  have hker : RingHom.ker (Polynomial.evalRingHom c) =
      Ideal.span ({Polynomial.X - Polynomial.C c} : Set (Polynomial k)) := by
    ext p
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  rw [← hker]
  exact RingHom.ker_isPrime (Polynomial.evalRingHom c)

theorem OMA.solution : type_of% @OMA.S_mo_41084.main := by
  constructor
  · -- Part 1: No integral domain is isomorphic to a product of r ≥ 2 nontrivial rings
    intro R _ _ r S _ _ hr
    refine ⟨fun e => ?_⟩
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    have hne_idx : i₀ ≠ i₁ := by simp [i₀, i₁]
    classical
    let x : ∀ i : Fin r, S i := fun i => if i = i₀ then 1 else 0
    let y : ∀ i : Fin r, S i := fun i => if i = i₁ then 1 else 0
    have hx : x ≠ 0 := by
      intro h0
      have h := congrFun h0 i₀
      simp [x] at h
    have hy : y ≠ 0 := by
      intro h0
      have h := congrFun h0 i₁
      simp [y] at h
    have hxy : x * y = 0 := by
      ext i
      simp only [Pi.mul_apply, Pi.zero_apply, x, y]
      by_cases h0 : i = i₀
      · subst h0
        rw [if_pos rfl, if_neg hne_idx, mul_zero]
      · rw [if_neg h0, zero_mul]
    have hmul : e.symm x * e.symm y = 0 := by
      rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hx (by simpa using congrArg e h1)
    · exact hy (by simpa using congrArg e h2)
  · -- Part 2: Nodal cubic normalization k[x, y]/(y^2 - x^2(x+1)) → k[T]
    intro k _ h2
    let φ0 : MvPolynomial (Fin 2) k →+* Polynomial k :=
      MvPolynomial.eval₂Hom (Polynomial.C)
        ![Polynomial.X ^ 2 - 1, Polynomial.X * (Polynomial.X ^ 2 - 1)]
    have hker : Ideal.span ({nodalPoly k} : Set (MvPolynomial (Fin 2) k)) ≤ RingHom.ker φ0 := by
      rw [Ideal.span_le]
      rintro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [nodalPoly, φ0, map_sub, map_pow, map_mul, map_add, map_one,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    let φ : NodalRing k →+* Polynomial k := Ideal.Quotient.lift _ φ0 hker
    let q₁ : Ideal (Polynomial k) := Ideal.span ({Polynomial.X - Polynomial.C 1} : Set (Polynomial k))
    let q₂ : Ideal (Polynomial k) := Ideal.span ({Polynomial.X - Polynomial.C (-1)} : Set (Polynomial k))
    have hq₁ : q₁.IsPrime := isPrime_span_X_sub_C 1
    have hq₂ : q₂.IsPrime := isPrime_span_X_sub_C (-1)
    have hne : q₁ ≠ q₂ := by
      intro heq
      have hmem : Polynomial.X - Polynomial.C 1 ∈ q₂ := by
        rw [← heq]; exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hmem
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmem
      apply h2
      calc (2 : k) = -(-1 - 1) := by ring
        _ = -0 := by rw [hmem]
        _ = 0 := neg_zero
    have hcomap : Ideal.comap φ q₁ = Ideal.comap φ q₂ := by
      ext z
      induction z using Submodule.Quotient.induction_on with
      | _ p =>
        change φ0 p ∈ q₁ ↔ φ0 p ∈ q₂
        rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.IsRoot.def]
        have heval : ∀ c : k, Polynomial.eval c (φ0 p) =
            MvPolynomial.eval ![c ^ 2 - 1, c * (c ^ 2 - 1)] p := by
          intro c
          change (Polynomial.evalRingHom c).comp φ0 p =
            MvPolynomial.eval₂Hom (RingHom.id k) ![c ^ 2 - 1, c * (c ^ 2 - 1)] p
          refine RingHom.congr_fun ?_ p
          apply MvPolynomial.ringHom_ext
          · intro a; simp [φ0]
          · intro i
            fin_cases i <;> simp [φ0]
        rw [heval 1, heval (-1)]
        have hvec : (![(1 : k) ^ 2 - 1, (1 : k) * ((1 : k) ^ 2 - 1)] : Fin 2 → k) =
            ![(-1 : k) ^ 2 - 1, (-1 : k) * ((-1 : k) ^ 2 - 1)] := by
          ext i; fin_cases i <;> simp
        rw [hvec]
    refine ⟨φ, q₁, q₂, hq₁, hq₂, hne, hcomap, ⟨fun e => ?_⟩⟩
    have hmul : e.symm (1, 0) * e.symm (0, 1) = 0 := by
      rw [← map_mul]
      have h0 : ((1, 0) : Localization.AtPrime q₁ × Localization.AtPrime q₂) * (0, 1) = 0 := by
        ext <;> simp
      rw [h0, map_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2'
    · have h := congrArg (fun z => (e z).1) h1
      simp at h
    · have h := congrArg (fun z => (e z).2) h2'
      simp at h
