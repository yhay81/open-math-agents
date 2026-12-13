import OMAStatements.S_mo_172931
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA_Helpers

section AlternatingHelpers

private lemma update_zero {E : Type} (u v w : E) :
    Function.update ![u, v] (0 : Fin 2) w = ![w, v] := by
  ext i
  fin_cases i <;> rfl

private lemma update_one {E : Type} (u v w : E) :
    Function.update ![u, v] (1 : Fin 2) w = ![u, w] := by
  ext i
  fin_cases i <;> rfl

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private lemma alt_add_first (ω : AlternatingMap ℝ E ℝ (Fin 2)) (u₁ u₂ v : E) :
    ω ![u₁ + u₂, v] = ω ![u₁, v] + ω ![u₂, v] := by
  have h := ω.map_update_add ![u₁, v] 0 u₁ u₂
  simpa only [update_zero] using h

private lemma alt_smul_first (ω : AlternatingMap ℝ E ℝ (Fin 2)) (c : ℝ) (u v : E) :
    ω ![c • u, v] = c * ω ![u, v] := by
  have h := ω.map_update_smul ![u, v] 0 c u
  simpa only [update_zero, smul_eq_mul] using h

private lemma alt_add_second (ω : AlternatingMap ℝ E ℝ (Fin 2)) (u v₁ v₂ : E) :
    ω ![u, v₁ + v₂] = ω ![u, v₁] + ω ![u, v₂] := by
  have h := ω.map_update_add ![u, v₁] 1 v₁ v₂
  simpa only [update_one] using h

private lemma alt_smul_second (ω : AlternatingMap ℝ E ℝ (Fin 2)) (u : E) (c : ℝ) (v : E) :
    ω ![u, c • v] = c * ω ![u, v] := by
  have h := ω.map_update_smul ![u, v] 1 c v
  simpa only [update_one, smul_eq_mul] using h

private lemma alt_swap (ω : AlternatingMap ℝ E ℝ (Fin 2)) (u v : E) :
    ω ![v, u] = -ω ![u, v] := by
  have h := ω.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  have hswap : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
    ext i
    fin_cases i <;> rfl
  rw [hswap] at h
  exact h

end AlternatingHelpers

section LefschetzInjectivity

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private lemma eq_zero_of_wedge_eq_zero
    (hdim : 3 ≤ Module.finrank ℝ E)
    (ω : AlternatingMap ℝ E ℝ (Fin 2))
    (hnondeg : ∀ u : E, (∀ v : E, ω ![u, v] = 0) → u = 0)
    (α : E →ₗ[ℝ] ℝ)
    (hwedge : ∀ x y z : E,
      α x * ω ![y, z] + α y * ω ![z, x] + α z * ω ![x, y] = 0) :
    α = 0 := by
  by_contra hα
  have hex : ∃ x : E, α x ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hex
  let K : Submodule ℝ E := LinearMap.ker α
  have hK_dim : 2 ≤ Module.finrank ℝ K := by
    have hrn := LinearMap.finrank_range_add_finrank_ker α
    have hrange : Module.finrank ℝ (LinearMap.range α) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.range α)
          ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    change 2 ≤ Module.finrank ℝ (LinearMap.ker α)
    omega
  let φ : K →ₗ[ℝ] ℝ :=
    { toFun := fun y => ω ![x, y.1]
      map_add' := fun y₁ y₂ => alt_add_second ω x y₁.1 y₂.1
      map_smul' := fun c y => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact alt_smul_second ω x c y.1 }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.range φ)
          ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    omega
  obtain ⟨y, hy_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  let y₀ : E := y.1.1
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    apply hy_ne
    exact Subtype.ext (Subtype.ext h0)
  have hy₀_ker : α y₀ = 0 := y.1.2
  have hy₀_x : ω ![x, y₀] = 0 := y.2
  have hy₀_K : ∀ w : E, α w = 0 → ω ![w, y₀] = 0 := by
    intro w hw
    have h := hwedge x w y₀
    rw [hw, hy₀_ker] at h
    simp only [zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hx
  have hy₀_all : ∀ v : E, ω ![y₀, v] = 0 := by
    intro v
    rw [alt_swap ω v y₀]
    set c : ℝ := α v / α x
    set w : E := v - c • x
    have hw_ker : α w = 0 := by
      simp only [w, c, map_sub, map_smul, smul_eq_mul]
      field_simp [hx]
      ring
    have hv_eq : v = w + c • x := by
      simp [w]
    rw [hv_eq, alt_add_first, alt_smul_first, hy₀_K w hw_ker, hy₀_x]
    ring
  exact hy₀_ne (hnondeg y₀ hy₀_all)

end LefschetzInjectivity

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_172931.main := by
  intro E _ _ _ _ _ hdimC U hU_open hU_conn ω hnondeg s hs_diff hwedge p hp q hq
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hdimR : 3 ≤ Module.finrank ℝ E := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex] at hmul
    omega
  have hfderiv_zero : U.EqOn (fderiv ℝ s) 0 := by
    intro r hr
    have hlin : (fderiv ℝ s r).toLinearMap = 0 :=
      eq_zero_of_wedge_eq_zero hdimR (ω r) (hnondeg r hr) (fderiv ℝ s r).toLinearMap
        (hwedge r hr)
    ext v
    exact LinearMap.congr_fun hlin v
  exact hU_open.is_const_of_fderiv_eq_zero hU_conn hs_diff hfderiv_zero hp hq
