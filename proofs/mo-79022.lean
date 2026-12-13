import OMAStatements.S_mo_79022
import Mathlib

open OMA.S_mo_79022 Matrix

private lemma single_mem {k : Type} [CommRing k] {n : ℕ} {a b : Fin n} (h : a < b) :
    single a b (1 : k) ∈ nPlus k n := by
  intro i j hij
  simp only [single_apply]
  split_ifs with hh
  · obtain ⟨rfl, rfl⟩ := hh; exact absurd h (not_lt.2 hij)
  · rfl

private noncomputable def E {k : Type} [CommRing k] {n : ℕ} (a b : Fin n) : nPlus k n :=
  if h : a < b then ⟨single a b 1, single_mem h⟩ else 0

private lemma trace_single {k : Type} [CommRing k] {n : ℕ} (a b : Fin n)
    (Y : Matrix (Fin n) (Fin n) k) : (single a b (1 : k) * Y).trace = Y b a := by
  rw [trace_single_mul]; simp

private lemma decomp {k : Type} [CommRing k] {n : ℕ} (X : nPlus k n) :
    X = ∑ a, ∑ b, (X : Matrix (Fin n) (Fin n) k) a b • E a b := by
  apply Subtype.ext
  ext i j
  simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply, E]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : i < j
    · simp [h]
    · simp [h, X.2 i j (not_lt.1 h)]
  · intro b _ hb
    split_ifs <;> simp [single_apply, hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp [single_apply, ha]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_79022.main := by
  intro k _ n φ
  let Y : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => φ (E j i)
  have hY : Y ∈ nMinus k n := by
    intro i j h
    simp [Y, E, not_lt.2 h]
  refine ⟨⟨Y, hY⟩, fun X => ?_, fun Z hZ => ?_⟩
  · conv_lhs => rw [decomp X]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => rfl]
    simp [Y]
  · apply Subtype.ext
    ext i j
    by_cases h : j < i
    · have := hZ ⟨_, single_mem h⟩
      rw [trace_single] at this
      simp [Y, E, h, this]
    · exact (Z.2 i j (not_lt.1 h)).trans (hY i j (not_lt.1 h)).symm
