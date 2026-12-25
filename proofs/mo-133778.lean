import OMAStatements.S_mo_133778
import Mathlib

open OMA.S_mo_133778

theorem OMA.solution : type_of% @OMA.S_mo_133778.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g k; unfold punctChi punctB1; omega
  · intro k; unfold punctChi; constructor <;> omega
  · intro k₀ k₁; unfold punctChi punctB1; constructor <;> constructor <;> omega
  · simp [punctChi, punctB1]
  · intro g k; unfold punctChi; omega
  · intro h11 h21
    unfold cy3Chi
    exact ⟨by omega, ⟨h11 - h21, rfl⟩, fun h => by omega, by norm_num, by norm_num⟩
