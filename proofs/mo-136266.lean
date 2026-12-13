import OMAStatements.S_mo_136266
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace MO136266Proof

open OMA.S_mo_136266

private theorem main_proof :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], Module.Projective K V) ∧
    (∀ (K : Type) [Field K],
      (∀ f : ℕ → K, ∃ g : ℕ → K, f * g * f = f) ∧
      ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
          (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id) := by
  constructor
  · intro K V _ _ _
    have : Module.Free K V := Module.Free.of_basis (Module.Basis.ofVectorSpace K V)
    exact Module.Projective.of_free
  · intro K _
    constructor
    · intro f
      refine ⟨fun n => (f n)⁻¹, ?_⟩
      funext n
      change f n * (f n)⁻¹ * f n = f n
      by_cases h : f n = 0
      · simp [h]
      · rw [mul_inv_cancel₀ h, one_mul]
    · rintro ⟨s, hs⟩
      let I := finSuppIdeal K
      let e : ℕ → K := s (Submodule.mkQ I 1)
      have h1e_ker : Submodule.mkQ I (1 - e) = 0 := by
        rw [map_sub]
        have hse : Submodule.mkQ I e = Submodule.mkQ I 1 :=
          LinearMap.congr_fun hs (Submodule.mkQ I 1)
        rw [hse, sub_self]
      have h1e_mem : 1 - e ∈ I := (Submodule.Quotient.mk_eq_zero I).mp h1e_ker
      have hfin : (Function.support (1 - e)).Finite := h1e_mem
      let S : Finset ℕ := hfin.toFinset
      let n : ℕ := S.sup id + 1
      have hn_not : n ∉ Function.support (1 - e) := by
        intro hmem
        have hmemS : n ∈ S := hfin.mem_toFinset.mpr hmem
        have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmemS
        omega
      have hen : e n = 1 := by
        simp only [Function.mem_support, Pi.sub_apply, Pi.one_apply, not_not] at hn_not
        exact (sub_eq_zero.mp hn_not).symm
      let δ : ℕ → K := fun k => if k = n then 1 else 0
      have hδ_mem : δ ∈ I := by
        show (Function.support δ).Finite
        refine (Set.finite_singleton n).subset ?_
        intro k hk
        simp only [Function.mem_support, δ] at hk
        by_contra hne
        exact hk (if_neg hne)
      have hδ_zero : Submodule.mkQ I δ = 0 :=
        (Submodule.Quotient.mk_eq_zero I).mpr hδ_mem
      have hδe : δ * e = 0 := by
        calc δ * e
            = δ • s (Submodule.mkQ I 1) := rfl
          _ = s (δ • Submodule.mkQ I 1) := (s.map_smul δ _).symm
          _ = s (Submodule.mkQ I (δ • (1 : ℕ → K))) := by rw [← map_smul]
          _ = s (Submodule.mkQ I δ) := by simp
          _ = s 0 := by rw [hδ_zero]
          _ = 0 := map_zero s
      have hcontra : (δ * e) n = 0 := congrFun hδe n
      change δ n * e n = 0 at hcontra
      simp only [δ, ↓reduceIte, hen, mul_one] at hcontra
      exact one_ne_zero hcontra

end MO136266Proof

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := MO136266Proof.main_proof
