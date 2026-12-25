import OMAStatements.S_mo_403967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403967.main := by
  classical
  intro K _ n W hinv
  have hker : ∀ v : Fin (n + 1) → K,
      OMA.S_mo_403967.shift K (n + 1) v = 0 ↔ ∀ i : Fin (n + 1), i ≠ 0 → v i = 0 := by
    intro v
    constructor
    · intro hv i hi
      have hlt : i.val - 1 + 1 < n + 1 := by omega
      have hval := congrFun hv ⟨i.val - 1, by omega⟩
      simp only [OMA.S_mo_403967.shift, hlt, dite_true, Pi.zero_apply] at hval
      convert hval using 2
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      ext; dsimp; omega
    · intro h
      funext i
      simp only [OMA.S_mo_403967.shift, Pi.zero_apply]
      split_ifs with hlt
      · exact h ⟨i.val + 1, hlt⟩ (by intro he; have := congrArg Fin.val he; simp at this)
      · rfl
  refine ⟨hker, fun hne => ?_⟩
  have hiter : ∀ (k : ℕ) (v : Fin (n + 1) → K), v ∈ W → (OMA.S_mo_403967.shift K (n + 1))^[k] v ∈ W := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact hinv _ (ih v hv)
  have hiter_eq : ∀ (k : ℕ) (v : Fin (n + 1) → K) (i : Fin (n + 1)),
      (OMA.S_mo_403967.shift K (n + 1))^[k] v i = if h : i.val + k < n + 1 then v ⟨i.val + k, h⟩ else 0 := by
    intro k
    induction k with
    | zero =>
      intro v i; simp [i.isLt]
    | succ k ih =>
      intro v i
      rw [Function.iterate_succ_apply']
      simp only [OMA.S_mo_403967.shift]
      split_ifs with h1 h2
      · rw [ih]; simp [show i.val + 1 + k < n + 1 by omega]
        congr 1; ext; dsimp; omega
      · rw [ih]; simp [show ¬ i.val + 1 + k < n + 1 by omega]
      · omega
      · rfl
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ i : Fin (n + 1), v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv0 (funext hall)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => v i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m : Fin (n + 1) := S.max' hSne
  have hm_ne : v m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hmax : ∀ i : Fin (n + 1), m < i → v i = 0 := by
    intro i hi
    by_contra hvi
    have := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
    exact not_lt_of_ge this hi
  let w : Fin (n + 1) → K := (OMA.S_mo_403967.shift K (n + 1))^[m.val] v
  have hwW : w ∈ W := hiter m.val v hvW
  have hw_eq : w = v m • (Pi.single 0 1 : Fin (n + 1) → K) := by
    funext i
    simp only [w, hiter_eq, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp [m.isLt]
    · simp only [Pi.single_eq_of_ne hi, mul_zero]
      split_ifs with hlt
      · exact hmax ⟨i.val + m.val, hlt⟩ (by show m.val < i.val + m.val; have : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)); omega)
      · rfl
  have hsmul : (v m)⁻¹ • w ∈ W := W.smul_mem _ hwW
  rwa [hw_eq, smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at hsmul
