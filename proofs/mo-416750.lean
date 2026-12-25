import OMAStatements.S_mo_416750
import Mathlib

namespace OMA.P_mo_416750

open OMA.S_mo_416750
open scoped ComplexOrder

lemma finrank_ker_conjTranspose {n m : ℕ} (D : Matrix (Fin m) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.ker D.conjTranspose.mulVecLin) =
      Module.finrank ℂ ((Fin m → ℂ) ⧸ LinearMap.range D.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker D.conjTranspose.mulVecLin
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range D.mulVecLin)
  have hrk : Module.finrank ℂ (LinearMap.range D.conjTranspose.mulVecLin) =
      Module.finrank ℂ (LinearMap.range D.mulVecLin) := by
    change D.conjTranspose.rank = D.rank
    rw [Matrix.rank_conjTranspose]
  omega

end OMA.P_mo_416750

open OMA.P_mo_416750 OMA.S_mo_416750 in
theorem OMA.solution : type_of% @OMA.S_mo_416750.main := by
  intro n m A D G P u v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hH
    refine ⟨?_, ?_⟩
    · unfold cIndex
      have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A.mulVecLin)
      omega
    · intro hu
      calc cInner u (A.mulVec v)
          = ∑ i : Fin n, ∑ j : Fin n, star (u i) * (A i j * v j) := by
              simp only [cInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ i : Fin n, star (A j i * u i) * v j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have hji : star (A j i) = A i j := by
                have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hH
                simpa [Matrix.conjTranspose_apply] using this
              rw [star_mul', hji]; ring
        _ = ∑ j : Fin n, star (A.mulVec u j) * v j := by
              refine Finset.sum_congr rfl fun j _ => by
                simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
        _ = 0 := by simp [hu]
  · simp [chiralD, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose]
  · constructor
    · simp [chiralG, Matrix.fromBlocks_multiply]
    · simp [chiralG, chiralD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  · rw [finrank_ker_conjTranspose D]
    have h1 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range D.mulVecLin)
    have hfn : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
    have hfm : Module.finrank ℂ (Fin m → ℂ) = m := Module.finrank_fin_fun ℂ
    omega
  · intro hG2 hGA hGP
    refine ⟨?_, ?_⟩
    · rintro x ⟨hAx, hPx⟩
      constructor
      · have : A.mulVec (G.mulVec x) = -(G.mulVec (A.mulVec x)) := by
          rw [Matrix.mulVec_mulVec, show A * G = -(G * A) by rw [hGA, neg_neg],
            Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
        rw [this, hAx, Matrix.mulVec_zero, neg_zero]
      · rw [Matrix.mulVec_mulVec, ← hGP, ← Matrix.mulVec_mulVec, hPx]
    · intro x
      rw [Matrix.mulVec_mulVec, hG2, Matrix.one_mulVec]
