import OMAStatements.S_mo_459806
import Mathlib

open OMA.S_mo_459806

theorem OMA.solution : type_of% @OMA.S_mo_459806.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g n
    unfold modDim
    constructor <;> omega
  · intro g₁ g₂ n₁ n₂ h1 h2
    unfold modDim
    constructor <;> omega
  · intro g n hg h
    unfold modDim
    constructor <;> omega
  · intro hfg
    rcases hfg with ⟨s, hs⟩
    let N : ℕ := s.sup fun p => p.vars.sup id + 1
    let g : ℕ → Polynomial ℚ := fun i => if i = N then Polynomial.X else 0
    let ev : MvPolynomial ℕ ℚ →+* Polynomial ℚ := (MvPolynomial.aeval g).toRingHom
    have hconst0 : ∀ q ∈ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)),
        MvPolynomial.constantCoeff q = 0 := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨n, rfl⟩
          simp
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx]
    have hkill : ∀ p ∈ s, ev p = 0 := by
      intro p hp
      have hp_mem : p ∈ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) := by
        rw [← hs]
        exact Ideal.subset_span hp
      have hc0 : MvPolynomial.constantCoeff p = 0 := hconst0 p hp_mem
      have hN_not : N ∉ p.vars := by
        intro hmemv
        have h1 : p.vars.sup id + 1 ≤ N :=
          Finset.le_sup (f := fun q : MvPolynomial ℕ ℚ => q.vars.sup id + 1) hp
        have h2 : N ≤ p.vars.sup id := Finset.le_sup (f := id) hmemv
        omega
      change MvPolynomial.aeval g p = 0
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine Finset.sum_eq_zero fun d hd => ?_
      by_cases hd0 : d = 0
      · subst hd0
        have hc : MvPolynomial.coeff 0 p = 0 := by
          simpa [MvPolynomial.constantCoeff_eq] using hc0
        simp [hc]
      · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hiv : i ∈ p.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨d, hd, hi⟩
        have hne : i ≠ N := fun h => hN_not (h ▸ hiv)
        have hprod0 : (∏ j ∈ d.support, g j ^ d j) = 0 :=
          Finset.prod_eq_zero hi (by simp [g, hne, zero_pow hdi])
        rw [hprod0, mul_zero]
    have hvanish : ∀ q ∈ Ideal.span (s : Set (MvPolynomial ℕ ℚ)), ev q = 0 := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem x hx => exact hkill x hx
      | zero => exact map_zero ev
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => change ev (r * x) = 0; rw [map_mul, hx, mul_zero]
    have hXN : MvPolynomial.X N ∈ Ideal.span (s : Set (MvPolynomial ℕ ℚ)) := by
      rw [hs]
      exact Ideal.subset_span ⟨N, rfl⟩
    have hbad : ev (MvPolynomial.X N) = 0 := hvanish _ hXN
    have hgood : ev (MvPolynomial.X N) = Polynomial.X := by
      change MvPolynomial.aeval g (MvPolynomial.X N) = Polynomial.X
      simp [g]
    rw [hgood] at hbad
    exact Polynomial.X_ne_zero hbad
