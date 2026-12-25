import OMAStatements.S_mse_4848183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · refine ⟨0, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨2, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨10, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨0, (1 / 4 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨2, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨10, (1 / 4 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨0, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨2, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨10, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨6, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨11, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨8, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨6, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨3, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨8, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨6, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨1, (1 / 2 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨8, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨9, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨4, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨1, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨5, (0 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨3, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨5, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨11, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨4, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
  · refine ⟨7, (1 : ℚ), by norm_num, by norm_num, by simp [OMA.S_mse_4848183.pointOn, OMA.S_mse_4848183.ends]; try norm_num⟩
