import OMAStatements.S_mo_474584
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Arithmetic

open OMA.S_mo_474584
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  rintro ⟨V, _, _, ⟨e⟩⟩
  have : Module.Free ℚ V := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ V)
  have : Module.Free ℚ (V ⊗[ℚ] V) := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ (V ⊗[ℚ] V))
  have hr : Module.rank ℚ ((V ⊗[ℚ] V) ⊗[ℚ] V) = Module.rank ℚ (ℚ × ℚ) := e.rank_eq
  rw [rank_tensorProduct', rank_tensorProduct', rank_prod', Module.rank_self] at hr
  set c := Module.rank ℚ V
  have htwo : (1 : Cardinal.{0}) + 1 = 2 := by norm_num
  rw [htwo] at hr
  by_cases hfin : c < Cardinal.aleph0
  · rw [Cardinal.lt_aleph0] at hfin
    obtain ⟨n, hn⟩ := hfin
    rw [hn] at hr
    have hnat : n * n * n = 2 := by
      have : ((n * n * n : ℕ) : Cardinal.{0}) = ((2 : ℕ) : Cardinal.{0}) := by
        simpa [Nat.cast_mul] using hr
      exact Nat.cast_injective this
    rcases n with _ | _ | n
    · simp at hnat
    · simp at hnat
    · have hge : 2 * 2 * 2 ≤ (n + 2) * (n + 2) * (n + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      rw [hnat] at hge
      omega
  · push Not at hfin
    have hmul : c * c = c := Cardinal.mul_eq_self hfin
    rw [hmul, hmul] at hr
    rw [hr] at hfin
    exact not_lt_of_ge hfin (Cardinal.natCast_lt_aleph0 (n := 2))
