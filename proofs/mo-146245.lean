import OMAStatements.S_mo_146245
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open OMA.S_mo_146245

private lemma real_root_of_unity {x : ℝ} {n : ℕ} (hn : n ≠ 0) (hxn : x ^ n = 1) :
    x = 1 ∨ x = -1 := by
  have h1 : |x| ^ n = (1 : ℝ) ^ n := by
    rw [← abs_pow, hxn, abs_one, one_pow]
  have habs : |x| = 1 := (pow_left_inj₀ (abs_nonneg x) zero_le_one hn).1 h1
  exact (abs_eq zero_le_one).1 habs

theorem OMA.solution : type_of% @OMA.S_mo_146245.main := by
  refine ⟨fun x n hn hxn => real_root_of_unity hn hxn, ?_⟩
  intro V _ _ hfr f n hn hfn
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 1) ℝ V := Module.finBasisOfFinrankEq ℝ V hfr
  let v₀ : V := b 0
  have hv_span : ∀ v : V, v = (b.repr v 0) • v₀ := by
    intro v
    have h := (b.sum_repr v).symm
    simpa [v₀, Fin.sum_univ_one] using h
  let c : ℝ := b.repr (f v₀) 0
  have hfv : ∀ v : V, f v = c • v := by
    intro v
    rw [hv_span v, map_smul, hv_span (f v₀)]
    change b.repr v 0 • (c • v₀) = c • (b.repr v 0 • v₀)
    rw [smul_comm]
  have hpow : ∀ k : ℕ, (f ^ k) v₀ = c ^ k • v₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, hfv, smul_smul, pow_succ']
  have hv0_ne : v₀ ≠ 0 := b.ne_zero 0
  have hcn : c ^ n = 1 := by
    have h1 : (f ^ n) v₀ = v₀ := by rw [hfn]; rfl
    rw [hpow n] at h1
    have h2 : (c ^ n - 1) • v₀ = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with hc | hv
    · exact sub_eq_zero.1 hc
    · exact False.elim (hv0_ne hv)
  rcases real_root_of_unity hn hcn with hc | hc
  · left; intro v; simp [hfv v, hc]
  · right; intro v; simp [hfv v, hc]
