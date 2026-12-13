import OMAStatements.S_mo_333717
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Connected.Clopen

open OMA.S_mo_333717

theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  intro X _ R _ _ _ _ hdisc
  classical
  have hclopen : ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ Uᶜ.Nonempty := by
    by_contra hall
    push Not at hall
    apply hdisc
    intro U V hU hV hcov ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hV_eq : V = Uᶜ := by
      ext z
      constructor
      · intro hzV hzU
        have : z ∈ Set.univ ∩ (U ∩ V) := ⟨trivial, hzU, hzV⟩
        rw [hdisj] at this
        exact this
      · intro hzU
        rcases hcov (Set.mem_univ z) with h | h
        · exact absurd h hzU
        · exact h
    have hUcl : IsClopen U := ⟨by rw [← compl_compl U, ← hV_eq]; exact hV.isClosed_compl, hU⟩
    have hUc_ne : Uᶜ.Nonempty := ⟨y, hV_eq ▸ hyV⟩
    exact absurd hUc_ne (Set.not_nonempty_iff_eq_empty.mpr (hall U hUcl ⟨x, hxU⟩))
  obtain ⟨U, hUcl, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hclopen
  let f : X → R := fun x => if x ∈ U then 1 else 0
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro S _
    have hpre : f ⁻¹' S =
        (if (1 : R) ∈ S then U else ∅) ∪ (if (0 : R) ∈ S then Uᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ U <;> simp [f, hx]
    rw [hpre]
    apply IsOpen.union
    · split_ifs
      · exact hUcl.isOpen
      · exact isOpen_empty
    · split_ifs
      · exact hUcl.isClosed.isOpen_compl
      · exact isOpen_empty
  let e : C(X, R) := ⟨f, hf_cont⟩
  have hidem : e * e = e := by
    ext x
    change f x * f x = f x
    by_cases hx : x ∈ U <;> simp [f, hx]
  have hpow : ∀ k : ℕ, 1 ≤ k → e ^ k = e := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        rw [pow_succ, ih (by omega), hidem]
  refine ⟨e, hidem, ?_, ?_⟩
  · intro k hk h0
    rw [hpow k hk] at h0
    have := congrArg (fun g : C(X, R) => g x₀) h0
    simp only [e, ContinuousMap.coe_mk, ContinuousMap.zero_apply, f, if_pos hx₀] at this
    exact one_ne_zero this
  · rintro ⟨r, hr⟩
    have h1 := congrArg (fun g : C(X, R) => g x₀) hr
    have h0 := congrArg (fun g : C(X, R) => g y₀) hr
    simp only [e, ContinuousMap.coe_mk, ContinuousMap.const_apply, f, if_pos hx₀,
      if_neg (show y₀ ∉ U from hy₀)] at h1 h0
    exact one_ne_zero (h1.trans h0.symm)
