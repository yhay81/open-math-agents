import OMAStatements.S_mo_383938
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_383938

theorem OMA.solution : type_of% @OMA.S_mo_383938.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jonesIndex
    norm_num [Real.cos_pi_div_three]
  · unfold jonesIndex
    norm_num [Real.cos_pi_div_four, div_pow]
  · unfold jonesIndex
    norm_num [Real.cos_pi_div_six, div_pow]
  · intro m n hm hmn
    unfold jonesIndex
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hmn_r : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    have hlt : Real.pi / (n : ℝ) < Real.pi / (m : ℝ) :=
      div_lt_div_of_pos_left Real.pi_pos hm_pos hmn_r
    have hn_mem : Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨div_nonneg Real.pi_pos.le hn_pos.le, ?_⟩
      exact div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ n by omega))
    have hm_mem : Real.pi / (m : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨div_nonneg Real.pi_pos.le hm_pos.le, ?_⟩
      exact div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ m by omega))
    have hcos_lt : Real.cos (Real.pi / (m : ℝ)) < Real.cos (Real.pi / (n : ℝ)) :=
      Real.strictAntiOn_cos hn_mem hm_mem hlt
    have hcos_pos : 0 < Real.cos (Real.pi / (m : ℝ)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [div_pos Real.pi_pos hm_pos, Real.pi_pos]
      · have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : Real.pi / (m : ℝ) ≤ Real.pi / 3 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
        linarith [Real.pi_pos]
    nlinarith
  · intro n hn
    unfold jonesIndex
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_mem : Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨div_nonneg Real.pi_pos.le hn_pos.le, ?_⟩
      exact div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ n by omega))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hcos_lt : Real.cos (Real.pi / (n : ℝ)) < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos h0_mem hn_mem (div_pos Real.pi_pos hn_pos)
    have hcos_nn : 0 ≤ Real.cos (Real.pi / (n : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos]
      · have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 : Real.pi / (n : ℝ) ≤ Real.pi / 3 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
        linarith [Real.pi_pos]
    nlinarith
  · have hdiv : Filter.Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcos : Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi / (n : ℝ))) Filter.atTop (nhds 1) := by
      have h := Real.continuous_cos.continuousAt.tendsto.comp hdiv
      simpa only [Function.comp_def, Real.cos_zero] using h
    have hsq : Filter.Tendsto (fun n : ℕ => 4 * (Real.cos (Real.pi / (n : ℝ))) ^ 2)
        Filter.atTop (nhds (4 * 1 ^ 2)) :=
      (hcos.pow 2).const_mul 4
    change Filter.Tendsto (fun n : ℕ => 4 * (Real.cos (Real.pi / (n : ℝ))) ^ 2) Filter.atTop (nhds 4)
    simpa using hsq
