import OMAStatements.S_mo_425165
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open OMA.S_mo_425165

namespace OMA_Helpers_mo_425165

private noncomputable def T (t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0 + t * x 1 - (t ^ 2 / 2) * x 2, x 1 - t * x 2, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private def e0 : Fin 3 → ℝ := ![1, 0, 0]
private def e1 : Fin 3 → ℝ := ![0, 1, 0]
private def e2 : Fin 3 → ℝ := ![0, 0, 1]

private lemma eq_top_of_mem_nz2 {W : Submodule ℝ (Fin 3 → ℝ)}
    (hinv : ∀ t, ∀ v ∈ W, T t v ∈ W) {w : Fin 3 → ℝ} (hwW : w ∈ W) (hw2 : w 2 ≠ 0) :
    W = ⊤ := by
  have h1 : T 1 w - w ∈ W := W.sub_mem (hinv 1 w hwW) hwW
  have h2 : T 2 w - (2 : ℝ) • T 1 w + w ∈ W :=
    W.add_mem (W.sub_mem (hinv 2 w hwW) (W.smul_mem 2 (hinv 1 w hwW))) hwW
  have he0_eq : (-w 2)⁻¹ • (T 2 w - (2 : ℝ) • T 1 w + w) = e0 := by
    ext i
    fin_cases i
    · simp [T, e0]
      field_simp [hw2]
      ring
    · simp [T, e0]; right; ring
    · simp [T, e0]; right; ring
  have he0 : e0 ∈ W := he0_eq ▸ W.smul_mem (-w 2)⁻¹ h2
  have he1_eq : (-w 2)⁻¹ • ((T 1 w - w) - (w 1 - w 2 / 2) • e0) = e1 := by
    ext i
    fin_cases i
    · simp [T, e0, e1]; right; ring
    · simp [T, e0, e1]
      field_simp [hw2]
    · simp [T, e0, e1]
  have he1 : e1 ∈ W := he1_eq ▸ W.smul_mem (-w 2)⁻¹ (W.sub_mem h1 (W.smul_mem _ he0))
  have he2_eq : (w 2)⁻¹ • (w - w 0 • e0 - w 1 • e1) = e2 := by
    ext i
    fin_cases i
    · simp [e0, e1, e2]
    · simp [e0, e1, e2]
    · simp [e0, e1, e2, inv_mul_cancel₀ hw2]
  have he2 : e2 ∈ W :=
    he2_eq ▸ W.smul_mem (w 2)⁻¹ (W.sub_mem (W.sub_mem hwW (W.smul_mem _ he0)) (W.smul_mem _ he1))
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by
    ext i
    fin_cases i <;> simp [e0, e1, e2]
  rw [hv]
  exact W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)

end OMA_Helpers_mo_425165

theorem OMA.solution : type_of% @OMA.S_mo_425165.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ B hpos W w hwW horth
    by_contra hne
    have hlt : 0 < B w w := hpos w hne
    have heq : B w w = 0 := horth w hwW
    exact (ne_of_gt hlt) heq
  · refine ⟨OMA_Helpers_mo_425165.T, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro t x y
      simp only [lorentzForm, OMA_Helpers_mo_425165.T, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · ext x i
      fin_cases i <;> simp [OMA_Helpers_mo_425165.T]
    · intro s t
      ext x i
      fin_cases i <;> simp [OMA_Helpers_mo_425165.T] <;> ring
    · refine ⟨Submodule.span ℝ {OMA_Helpers_mo_425165.e0}, ?_, ?_, ?_, ?_⟩
      · intro hbot
        have hmem : OMA_Helpers_mo_425165.e0 ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) :=
          hbot ▸ Submodule.subset_span (Set.mem_singleton _)
        rw [Submodule.mem_bot] at hmem
        have h0 := congrFun hmem 0
        simp [OMA_Helpers_mo_425165.e0] at h0
      · intro htop
        have hmem : OMA_Helpers_mo_425165.e1 ∈ Submodule.span ℝ {OMA_Helpers_mo_425165.e0} := by
          rw [htop]; trivial
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        have h1 := congrFun hc 1
        simp [OMA_Helpers_mo_425165.e0, OMA_Helpers_mo_425165.e1] at h1
      · intro t v hv
        rw [Submodule.mem_span_singleton] at hv ⊢
        rcases hv with ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        ext i
        fin_cases i <;> simp [OMA_Helpers_mo_425165.T, OMA_Helpers_mo_425165.e0]
      · intro v hv
        rw [Submodule.mem_span_singleton] at hv
        rcases hv with ⟨c, rfl⟩
        simp [lorentzForm, OMA_Helpers_mo_425165.e0]
    · intro W hinv hnd hne
      by_cases hex2 : ∃ w ∈ W, w 2 ≠ 0
      · rcases hex2 with ⟨w, hwW, hw2⟩
        exact OMA_Helpers_mo_425165.eq_top_of_mem_nz2 hinv hwW hw2
      · exfalso
        push Not at hex2
        have hex : ∃ w ∈ W, w ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          rw [Submodule.eq_bot_iff]
          exact hall
        rcases hex with ⟨w, hwW, hw0⟩
        have hw2 : w 2 = 0 := hex2 w hwW
        have he0W : OMA_Helpers_mo_425165.e0 ∈ W := by
          by_cases hw1 : w 1 = 0
          · have hw00 : w 0 ≠ 0 := by
              intro h0
              apply hw0
              ext i
              fin_cases i
              · exact h0
              · exact hw1
              · exact hw2
            have heq : (w 0)⁻¹ • w = OMA_Helpers_mo_425165.e0 := by
              ext i
              fin_cases i
              · simp [OMA_Helpers_mo_425165.e0, inv_mul_cancel₀ hw00]
              · simp [OMA_Helpers_mo_425165.e0, hw1]
              · simp [OMA_Helpers_mo_425165.e0, hw2]
            exact heq ▸ W.smul_mem (w 0)⁻¹ hwW
          · have hdiff : OMA_Helpers_mo_425165.T 1 w - w ∈ W :=
              W.sub_mem (hinv 1 w hwW) hwW
            have heq : (w 1)⁻¹ • (OMA_Helpers_mo_425165.T 1 w - w) = OMA_Helpers_mo_425165.e0 := by
              ext i
              fin_cases i
              · simp [OMA_Helpers_mo_425165.T, OMA_Helpers_mo_425165.e0, hw2, inv_mul_cancel₀ hw1]
              · simp [OMA_Helpers_mo_425165.T, OMA_Helpers_mo_425165.e0, hw2]
              · simp [OMA_Helpers_mo_425165.T, OMA_Helpers_mo_425165.e0, hw2]
            exact heq ▸ W.smul_mem (w 1)⁻¹ hdiff
        have he0_zero : OMA_Helpers_mo_425165.e0 = 0 := by
          refine hnd OMA_Helpers_mo_425165.e0 he0W fun u huW => ?_
          have hu2 : u 2 = 0 := hex2 u huW
          simp [lorentzForm, OMA_Helpers_mo_425165.e0, hu2]
        have h0 := congrFun he0_zero 0
        simp [OMA_Helpers_mo_425165.e0] at h0
