import OMAStatements.S_mo_410214
import Mathlib

namespace OMA.P_mo_410214

open OMA.S_mo_410214
open scoped TensorProduct

end OMA.P_mo_410214

open OMA.P_mo_410214 OMA.S_mo_410214 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_410214.main := by
  intro K _ U V W _ _ _ _ _ _ _ _ f g A H R u p q w
  refine ⟨Module.finrank_tensorProduct,
    Subspace.dual_finrank_eq,
    ⟨Module.evalEquiv K V⟩,
    ?_,
    ?_,
    fun hw hpq => ⟨p, by omega⟩,
    fun hAH => ⟨fun h => by rw [h], fun h => Submodule.eq_of_le_of_finrank_eq hAH h⟩,
    fun hker => ⟨fun h => by
      have : u ∈ LinearMap.ker R := h
      rw [hker] at this; exact this, fun h => by rw [h, map_zero]⟩⟩
  · let b := Module.finBasis K V
    rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_id, Matrix.trace_one, Fintype.card_fin]
  · let bV := Module.finBasis K V
    let bW := Module.finBasis K W
    let bVW := bV.tensorProduct bW
    rw [LinearMap.trace_eq_matrix_trace K bVW,
      LinearMap.trace_eq_matrix_trace K bV,
      LinearMap.trace_eq_matrix_trace K bW]
    simp only [Matrix.trace, Matrix.diag]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.toMatrix_apply, bVW, Module.Basis.tensorProduct_apply,
      TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
    ring
