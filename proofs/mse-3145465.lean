import OMAStatements.S_mse_3145465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have hsound : ∀ C, OMA.S_mse_3145465.Marked D C →
      ∀ x, OMA.S_mse_3145465.satisfiesClause C x → ∃ A ∈ D, OMA.S_mse_3145465.satisfiesClause A x := by
    intro C hM
    induction hM with
    | input hmem => intro x hx; exact ⟨_, hmem, hx⟩
    | child i b _ _ ih =>
      intro x hx
      exact ih x fun l hl => hx l (List.mem_cons_of_mem _ hl)
    | merge i _ _ ih1 ih2 =>
      intro x hx
      cases hb : x i
      · refine ih2 x fun l hl => ?_
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hb
        · exact hx l hl
      · refine ih1 x fun l hl => ?_
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hb
        · exact hx l hl
  refine ⟨hsound, fun h3 x => ?_⟩
  let i0 : Fin (n + 3) := ⟨0, by omega⟩
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  let C : OMA.S_mse_3145465.Clause n := [(i0, x i0), (i1, x i1), (i2, x i2)]
  have hnd : (C.map Prod.fst).Nodup := by
    simp [C, i0, i1, i2, Fin.ext_iff]
  have hsat : OMA.S_mse_3145465.satisfiesClause C x := by
    intro l hl
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl
  exact hsound C (h3 C rfl hnd) x hsat
