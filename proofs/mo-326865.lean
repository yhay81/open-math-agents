import OMAStatements.S_mo_326865
import Mathlib

namespace OMA.P_mo_326865

open OMA.S_mo_326865

lemma lax_pow {n : ℕ} (L B : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hL : ∀ i j, HasDerivAt (fun s => L s i j) ((B t * L t - L t * B t) i j) t) (k : ℕ) :
    ∀ i j, HasDerivAt (fun s => ((L s) ^ k) i j) ((B t * (L t) ^ k - (L t) ^ k * B t) i j) t := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_apply]
    exact hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  | succ k ih =>
    intro i j
    have hmul_eq : ∀ s, ((L s) ^ (k + 1)) i j = ∑ r : Fin n, ((L s) ^ k) i r * L s r j := by
      intro s; rw [pow_succ, Matrix.mul_apply]
    have hderiv : HasDerivAt (fun s => ∑ r : Fin n, ((L s) ^ k) i r * L s r j)
        (∑ r : Fin n, ((B t * (L t) ^ k - (L t) ^ k * B t) i r * L t r j +
          ((L t) ^ k) i r * (B t * L t - L t * B t) r j)) t := by
      exact HasDerivAt.fun_sum fun r _ => (ih i r).mul (hL r j)
    have hrhs : (∑ r : Fin n, ((B t * (L t) ^ k - (L t) ^ k * B t) i r * L t r j +
          ((L t) ^ k) i r * (B t * L t - L t * B t) r j)) =
        (B t * (L t) ^ (k + 1) - (L t) ^ (k + 1) * B t) i j := by
      rw [Finset.sum_add_distrib]
      change ((B t * (L t) ^ k - (L t) ^ k * B t) * L t + (L t) ^ k * (B t * L t - L t * B t)) i j = _
      rw [Matrix.sub_mul, Matrix.mul_sub, pow_succ]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_assoc]
      ring
    rw [hrhs] at hderiv
    exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall hmul_eq)

lemma lax_trace_deriv {n : ℕ} (L B : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hL : ∀ i j, HasDerivAt (fun s => L s i j) ((B t * L t - L t * B t) i j) t) (k : ℕ) :
    HasDerivAt (fun s => ((L s) ^ k).trace) 0 t := by
  have hp := lax_pow L B t hL k
  have hsum : HasDerivAt (fun s => ∑ i : Fin n, ((L s) ^ k) i i)
      (∑ i : Fin n, (B t * (L t) ^ k - (L t) ^ k * B t) i i) t :=
    HasDerivAt.fun_sum fun i _ => hp i i
  have htr0 : (∑ i : Fin n, (B t * (L t) ^ k - (L t) ^ k * B t) i i) = 0 := by
    change (B t * (L t) ^ k - (L t) ^ k * B t).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (B t) ((L t) ^ k), sub_self]
  rw [htr0] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => rfl)

end OMA.P_mo_326865

open OMA.P_mo_326865 OMA.S_mo_326865 in
theorem OMA.solution : type_of% @OMA.S_mo_326865.main := by
  intro n k L B t a b
  have hl00 : todaL a b 0 0 = b := rfl
  have hl01 : todaL a b 0 1 = a := rfl
  have hl10 : todaL a b 1 0 = a := rfl
  have hl11 : todaL a b 1 1 = -b := rfl
  have hb00 : todaB a 0 0 = 0 := rfl
  have hb01 : todaB a 0 1 = a := rfl
  have hb10 : todaB a 1 0 = -a := rfl
  have hb11 : todaB a 1 1 = 0 := rfl
  refine ⟨fun hL => lax_pow L B t hL k,
    fun hL => lax_trace_deriv L B t hL k,
    ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro hall
    have hconst : ∀ s : ℝ, HasDerivAt (fun r => ((L r) ^ k).trace) 0 s :=
      fun s => lax_trace_deriv L B s (hall s) k
    have hdiff : Differentiable ℝ (fun r => ((L r) ^ k).trace) := fun s => (hconst s).differentiableAt
    have hd0 : ∀ s : ℝ, deriv (fun r => ((L r) ^ k).trace) s = 0 := fun s => (hconst s).deriv
    exact is_const_of_deriv_eq_zero hdiff hd0 t 0
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hl00, hl01, hl10, hl11, hb00, hb01, hb10, hb11]
      change _ = 2 * a ^ 2; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hl00, hl01, hl10, hl11, hb00, hb01, hb10, hb11]
      change _ = -2 * a * b; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hl00, hl01, hl10, hl11, hb00, hb01, hb10, hb11]
      change _ = -2 * a * b; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hl00, hl01, hl10, hl11, hb00, hb01, hb10, hb11]
      change _ = -2 * a ^ 2; ring
  · rw [Matrix.trace, Fin.sum_univ_two]; simp only [Matrix.diag_apply, hl00, hl11]; ring
  · rw [Matrix.det_fin_two, hl00, hl01, hl10, hl11]; ring
  · rw [pow_two, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hl00, hl01, hl10, hl11]; ring
