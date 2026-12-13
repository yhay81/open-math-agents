import OMAStatements.S_mo_398023
import Mathlib.LinearAlgebra.Quotient.Basic

theorem OMA.solution : type_of% @OMA.S_mo_398023.main := by
  intro R _ E _ _ E_inf _ _ d hsub hinf_sub H _ _ F hF_top hF_bot hF_anti gr
  have hsub_ge : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℕ,
      Subsingleton (E 2 p q) → Subsingleton (E r p q) := by
    intro r hr p q h2
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h1 : r = 1
      · subst h1; exact h2
      · exact hsub r p q (ih (by omega))
  have hstep_eq : ∀ n p q : ℕ, p + q = n → Subsingleton (E_inf p q) → F n p = F n (p + 1) := by
    intro n p q hpq hzero
    refine le_antisymm ?_ (hF_anti n p)
    intro x hx
    have hq0 : Submodule.Quotient.mk (p := (F n (p + 1)).comap (F n p).subtype) ⟨x, hx⟩ = 0 := by
      apply (gr n p q hpq).injective
      exact hzero.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    exact hq0
  constructor
  · intro hcol
    constructor
    · intro r hr p q hq
      have : Subsingleton (E r (p + r) (q + 1 - r)) :=
        hsub_ge r hr _ _ (hcol (p + r) (q + 1 - r) (by omega))
      ext x
      exact Subsingleton.elim _ _
    · intro n
      have hF1 : F n 1 = ⊥ := by
        have hdown : ∀ k : ℕ, k ≤ n → F n (n + 1 - k) = ⊥ := by
          intro k hk
          induction k with
          | zero => simpa using hF_bot n
          | succ k ih =>
            have hk' : k ≤ n := by omega
            have hprev := ih hk'
            have hp : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
            have hp_pos : 0 < n + 1 - (k + 1) := by omega
            have heq := hstep_eq n (n + 1 - (k + 1)) k (by omega)
              (hinf_sub _ _ (hcol _ _ hp_pos))
            rw [hp, hprev] at heq
            exact heq
        simpa using hdown n le_rfl
      refine ⟨hF1, ?_⟩
      intro eRight
      have hcomap : (F n 1).comap (F n 0).subtype = ⊥ := by
        rw [hF1]
        ext x
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
          ZeroMemClass.coe_eq_zero]
      have hmkQ_bij : Function.Bijective (((F n 1).comap (F n 0).subtype).mkQ) := by
        refine ⟨?_, Submodule.mkQ_surjective _⟩
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hcomap]
      let toF0 : H n →ₗ[R] F n 0 :=
        { toFun := fun x => ⟨x, (hF_top n).symm ▸ Submodule.mem_top⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have htoF0_bij : Function.Bijective toF0 := by
        refine ⟨fun x y h => congr_arg Subtype.val h, fun y => ⟨y.1, Subtype.ext rfl⟩⟩
      exact (gr n 0 n (Nat.zero_add n)).bijective.comp (hmkQ_bij.comp htoF0_bij)
  · intro hrow
    constructor
    · intro r hr p q hq
      have hq_pos : 0 < q := by omega
      have : Subsingleton (E r p q) := hsub_ge r hr p q (hrow p q hq_pos)
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx, map_zero, LinearMap.zero_apply]
    · intro n
      have hFn : F n n = ⊤ := by
        have hup : ∀ p : ℕ, p ≤ n → F n p = ⊤ := by
          intro p hp
          induction p with
          | zero => exact hF_top n
          | succ p ih =>
            have hprev := ih (by omega)
            have hq_pos : 0 < n - p := by omega
            have heq := hstep_eq n p (n - p) (by omega) (hinf_sub _ _ (hrow _ _ hq_pos))
            rw [← heq, hprev]
        exact hup n le_rfl
      refine ⟨hFn, ?_⟩
      intro eLeft heLeft
      have hcomap : (F n (n + 1)).comap (F n n).subtype = ⊥ := by
        rw [hF_bot n]
        ext x
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
          ZeroMemClass.coe_eq_zero]
      have hmkQ_bij : Function.Bijective (((F n (n + 1)).comap (F n n).subtype).mkQ) := by
        refine ⟨?_, Submodule.mkQ_surjective _⟩
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hcomap]
      have hcomp_bij : Function.Bijective (fun x : F n n => gr n n 0 (Nat.add_zero n) (Submodule.Quotient.mk x)) :=
        (gr n n 0 (Nat.add_zero n)).bijective.comp hmkQ_bij
      have heLeft_bij : Function.Bijective eLeft := by
        constructor
        · intro a b hab
          obtain ⟨x, rfl⟩ := hcomp_bij.2 a
          obtain ⟨y, rfl⟩ := hcomp_bij.2 b
          rw [heLeft x, heLeft y] at hab
          have hxy : x = y := Subtype.ext hab
          rw [hxy]
        · intro y
          let x : F n n := ⟨y, hFn.symm ▸ Submodule.mem_top⟩
          exact ⟨gr n n 0 (Nat.add_zero n) (Submodule.Quotient.mk x), heLeft x⟩
      refine ⟨heLeft_bij, ?_⟩
      intro ψ hψ
      ext y
      obtain ⟨z, rfl⟩ := heLeft_bij.2 y
      have h1 : ψ (eLeft z) = z := by
        have := congr_arg (fun f : E_inf n 0 →ₗ[R] E_inf n 0 => f z) hψ
        simpa using this
      simp only [LinearMap.comp_apply, LinearMap.id_apply, h1]
