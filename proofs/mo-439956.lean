import OMAStatements.S_mo_439956
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_439956.main := by
  dsimp only
  have hsq : ∀ (v : Fin 3 → ℂ) (ψ : (ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)),
      let cross : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun u w i =>
        match i with
        | ⟨0, _⟩ => u 1 * w 2 - u 2 * w 1
        | ⟨1, _⟩ => u 2 * w 0 - u 0 * w 2
        | ⟨2, _⟩ => u 0 * w 1 - u 1 * w 0
      let conjVec : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun v i => star (v i)
      let dot : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ := fun u w =>
        u 0 * w 0 + u 1 * w 1 + u 2 * w 2
      let cliff : (Fin 3 → ℂ) →
          ((ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)) →
          ((ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)) :=
        fun v ⟨⟨α0, α2⟩, ⟨α1, α3⟩⟩ =>
          ⟨⟨-(dot (conjVec v) α1), fun i => cross v α1 i - α3 * conjVec v i⟩,
           ⟨fun i => α0 * v i + cross (conjVec v) α2 i, dot v α2⟩⟩
      cliff v (cliff v ψ) = (-(dot (conjVec v) v)) • ψ := by
    intro v ⟨⟨α0, α2⟩, ⟨α1, α3⟩⟩
    dsimp only
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · ext i
      fin_cases i <;>
        (change _ = _; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
    · ext i
      fin_cases i <;>
        (change _ = _; simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
    · simp only [Prod.smul_snd, smul_eq_mul]
      ring
  refine ⟨hsq, ?_, ?_, ?_⟩
  · intro v ⟨α0, α2⟩ ⟨α1, α3⟩
    constructor
    · refine Prod.ext ?_ ?_
      · simp
      · ext i; fin_cases i <;> simp
    · refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> simp
      · simp
  · intro A
    exact A.2.2
  · intro D lam ⟨⟨a0, a2⟩, ⟨a1, a3⟩⟩ hlam hψ hDp hDm hkill
    let e1 : Fin 3 → ℂ := fun i => if i = 0 then 1 else 0
    constructor
    · intro hp0
      dsimp only at hp0
      have h1 := hkill e1
      have hD1 : (D e1 (0, (a1, a3))).1 = 0 := hDm e1 (a1, a3)
      rw [hp0] at h1
      rw [h1, Prod.smul_fst] at hD1
      have hcfst := (smul_eq_zero.mp hD1).resolve_left hlam
      have ha10 : a1 0 = 0 := by
        have := congrArg Prod.fst hcfst
        simpa [e1] using this
      have ha3 : a3 = 0 := by
        have := congrFun (congrArg Prod.snd hcfst) 0
        simpa [e1] using this
      have ha12 : a1 2 = 0 := by
        have := congrFun (congrArg Prod.snd hcfst) 1
        simpa [e1] using this
      have ha11 : a1 1 = 0 := by
        have := congrFun (congrArg Prod.snd hcfst) 2
        simpa [e1] using this
      apply hψ
      refine Prod.ext hp0 (Prod.ext ?_ ha3)
      ext i; fin_cases i <;> assumption
    · intro hm0
      dsimp only at hm0
      have h1 := hkill e1
      have hD1 : (D e1 ((a0, a2), 0)).2 = 0 := hDp e1 (a0, a2)
      rw [hm0] at h1
      rw [h1, Prod.smul_snd] at hD1
      have hcsnd := (smul_eq_zero.mp hD1).resolve_left hlam
      have ha20 : a2 0 = 0 := by
        have := congrArg Prod.snd hcsnd
        simpa [e1] using this
      have ha0 : a0 = 0 := by
        have := congrFun (congrArg Prod.fst hcsnd) 0
        simpa [e1] using this
      have ha22 : a2 2 = 0 := by
        have := congrFun (congrArg Prod.fst hcsnd) 1
        simpa [e1] using this
      have ha21 : a2 1 = 0 := by
        have := congrFun (congrArg Prod.fst hcsnd) 2
        simpa [e1] using this
      apply hψ
      refine Prod.ext (Prod.ext ha0 ?_) hm0
      ext i; fin_cases i <;> assumption
