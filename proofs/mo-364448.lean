import OMAStatements.S_mo_364448
import Mathlib.Tactic.Ring

open OMA.S_mo_364448 MeasureTheory

private lemma fin_sum_integral {m : ℕ} (x : Fin (m + 1) → ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    ∑ i : Fin m, ∫ s in x i.castSucc..x i.succ, f s = ∫ s in x 0..x (Fin.last m), f s := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j : Fin (k + 1) => x j.castSucc)
    simp only [Fin.succ_castSucc] at hprev ⊢
    rw [hprev]
    have h0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [h0, hsucc]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma fin_telescope {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (x i.succ - x i.castSucc) = x (Fin.last m) - x 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j : Fin (k + 1) => x j.castSucc)
    simp only [Fin.succ_castSucc] at hprev ⊢
    rw [hprev]
    have h0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [h0, hsucc]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_364448.main := by
  refine ⟨?_, ?_⟩
  · intro m x κ σ hκ
    refine ⟨?_, ?_, ?_⟩
    · rw [Equiv.sum_comp σ (fun i : Fin m => x i.succ - x i.castSucc)]
      exact fin_telescope x
    · rw [Equiv.sum_comp σ (fun i : Fin m => ∫ s in x i.castSucc..x i.succ, κ s)]
      exact fin_sum_integral x κ hκ
    · rw [Equiv.sum_comp σ (fun i : Fin m => ∫ s in x i.castSucc..x i.succ, |κ s|)]
      exact fin_sum_integral x (fun s => |κ s|) hκ.abs
  · intro m x c σ
    have hpiece : ∀ i : Fin m,
        ∫ _s in x (σ i).castSucc..x (σ i).succ, c =
          c * (x (σ i).succ - x (σ i).castSucc) := by
      intro i
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine ⟨hpiece, ?_⟩
    calc
      ∑ i : Fin m, ∫ _s in x (σ i).castSucc..x (σ i).succ, c
        = ∑ i : Fin m, c * (x (σ i).succ - x (σ i).castSucc) :=
          Finset.sum_congr rfl fun i _ => hpiece i
      _ = c * ∑ i : Fin m, (x (σ i).succ - x (σ i).castSucc) := (Finset.mul_sum _ _ _).symm
      _ = c * ∑ i : Fin m, (x i.succ - x i.castSucc) := by
          rw [Equiv.sum_comp σ (fun i : Fin m => x i.succ - x i.castSucc)]
      _ = c * (x (Fin.last m) - x 0) := by rw [fin_telescope x]
