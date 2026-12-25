import OMAStatements.S_mo_479475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479475.main := by
  intro A B HA HB _ _ _ _ _ _ _ _ actA actB
  have hinj : Function.Injective actA → Function.Injective actB →
      Function.Injective (TensorProduct.map actA actB) := by
    intro hA hB
    have hcomp : TensorProduct.map actA actB =
        (LinearMap.lTensor HA actB).comp (LinearMap.rTensor B actA) := by
      ext a b
      simp
    rw [hcomp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap actB hB).comp (Module.Flat.rTensor_preserves_injective_linearMap actA hA)
  have hsurj : Function.Surjective actA → Function.Surjective actB →
      Function.Surjective (TensorProduct.map actA actB) := by
    intro hA hB
    have hcomp : TensorProduct.map actA actB =
        (LinearMap.lTensor HA actB).comp (LinearMap.rTensor B actA) := by
      ext a b
      simp
    rw [hcomp]
    exact (LinearMap.lTensor_surjective HA hB).comp (LinearMap.rTensor_surjective B hA)
  refine ⟨hinj, hsurj, fun hA hB ↦ ⟨hinj hA.1 hB.1, hsurj hA.2 hB.2⟩, ?_⟩
  intro SA SB _ _ _ _ _ _ φ ψ hφ hψ hφim hψim a b ha hb
  rw [Complex.mul_re, hφim a, hψim b, mul_zero, sub_zero]
  exact mul_pos (hφ a ha) (hψ b hb)
