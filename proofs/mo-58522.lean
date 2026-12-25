import OMAStatements.S_mo_58522
import Mathlib

open OMA.S_mo_58522

namespace OMA.P_mo_58522

private lemma subspaceDeg_of_balanced {K : Type*} [Field K] {r : ℕ} (hr : 0 < r)
    {a : Fin r → ℤ} {k : ℤ} (hk : ∀ j, a j = k) (W : Submodule K (Fin r → K)) :
    subspaceDeg K a W = k * (Module.finrank K ↥W : ℤ) := by
  have himg : Finset.univ.image a = {k} := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩; exact hk j
    · rintro rfl; exact ⟨⟨0, hr⟩, hk ⟨0, hr⟩⟩
  have htop : hnFil K a k = ⊤ := by
    ext v
    simp only [hnFil, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, Submodule.mem_top, iff_true]
    intro j hj
    rw [hk j] at hj
    omega
  have hbot : hnFil K a (k + 1) = ⊥ := by
    ext v
    simp only [hnFil, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, Submodule.mem_bot]
    constructor
    · intro hv; funext j; exact hv j (by rw [hk j]; omega)
    · rintro rfl _ _; rfl
  unfold subspaceDeg
  rw [himg, Finset.sum_singleton, htop, hbot, inf_top_eq, inf_bot_eq]
  have hfr0 : Module.finrank K ↥(⊥ : Submodule K (Fin r → K)) = 0 := finrank_bot K _
  simp [hfr0]

private lemma subspaceDeg_single {K : Type*} [Field K] {r : ℕ} (a : Fin r → ℤ) (j₀ : Fin r) :
    subspaceDeg K a (Submodule.span K {Pi.single j₀ (1 : K)}) = a j₀ := by
  set v₀ : Fin r → K := Pi.single j₀ (1 : K)
  set W : Submodule K (Fin r → K) := Submodule.span K {v₀}
  have hv0_ne : v₀ ≠ 0 := by
    intro h
    have := congrFun h j₀
    simp [v₀] at this
  have hW_fr : Module.finrank K ↥W = 1 := finrank_span_singleton hv0_ne
  have hinf_eq : ∀ d : ℤ,
      Module.finrank K ↥(W ⊓ hnFil K a d) = if d ≤ a j₀ then 1 else 0 := by
    intro d
    by_cases hd : d ≤ a j₀
    · rw [if_pos hd]
      have hle : W ≤ hnFil K a d := by
        rw [Submodule.span_singleton_le_iff_mem]
        intro j hj
        by_cases hjj : j = j₀
        · subst hjj; omega
        · simp [v₀, Pi.single_eq_of_ne hjj]
      rw [inf_eq_left.mpr hle, hW_fr]
    · rw [if_neg hd]
      have hbot : W ⊓ hnFil K a d = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨hwW, hwF⟩
        change w ∈ Submodule.span K {v₀} at hwW
        rw [Submodule.mem_span_singleton] at hwW
        rcases hwW with ⟨c, rfl⟩
        have hc0 : c = 0 := by
          have := hwF j₀ (by omega)
          simpa [v₀] using this
        simp [hc0]
      rw [hbot, finrank_bot]
  unfold subspaceDeg
  have hmem : a j₀ ∈ Finset.univ.image a := Finset.mem_image_of_mem a (Finset.mem_univ j₀)
  rw [Finset.sum_eq_single (a j₀)]
  · rw [hinf_eq (a j₀), hinf_eq (a j₀ + 1)]
    have h1 : a j₀ ≤ a j₀ := le_rfl
    have h2 : ¬ (a j₀ + 1 ≤ a j₀) := by omega
    simp [h1, h2]
  · intro d _ hne
    rw [hinf_eq d, hinf_eq (d + 1)]
    by_cases hlt : d < a j₀
    · have h1 : d ≤ a j₀ := by omega
      have h2 : d + 1 ≤ a j₀ := by omega
      simp [h1, h2]
    · have hgt : a j₀ < d := by omega
      have h1 : ¬ (d ≤ a j₀) := by omega
      have h2 : ¬ (d + 1 ≤ a j₀) := by omega
      simp [h1, h2]
  · intro h; exact absurd hmem h

private lemma balanced_of_le_avg {r : ℕ} (hr : 0 < r) {a : Fin r → ℤ}
    (hle : ∀ j : Fin r, a j * (r : ℤ) ≤ bundleDeg a) : IsBalanced a := by
  have heq : ∀ j : Fin r, a j * (r : ℤ) = bundleDeg a := by
    by_contra h
    push_neg at h
    rcases h with ⟨j₀, hj₀⟩
    have hlt : a j₀ * (r : ℤ) < bundleDeg a := lt_of_le_of_ne (hle j₀) hj₀
    have hsum_lt : ∑ j : Fin r, a j * (r : ℤ) < ∑ _j : Fin r, bundleDeg a :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ j₀, hlt⟩
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    unfold bundleDeg at hsum_lt
    linarith
  refine ⟨a ⟨0, hr⟩, fun j => ?_⟩
  have h1 := heq j
  have h2 := heq ⟨0, hr⟩
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  exact mul_right_cancel₀ hr' (h1.trans h2.symm)

end OMA.P_mo_58522

open OMA.P_mo_58522

theorem OMA.solution : type_of% @OMA.S_mo_58522.main := by
  intro K _ r hr a
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsSubspaceSemistable K a ↔ IsBalanced a
    constructor
    · intro hss
      refine balanced_of_le_avg hr (fun j => ?_)
      have hv0 : (Pi.single j (1 : K) : Fin r → K) ≠ 0 := by
        intro h; have := congrFun h j; simp at this
      have hne : Submodule.span K {(Pi.single j (1 : K) : Fin r → K)} ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        exact ⟨Pi.single j (1 : K), Submodule.subset_span (Set.mem_singleton _), hv0⟩
      have h := hss _ hne
      rw [subspaceDeg_single a j, finrank_span_singleton hv0] at h
      simpa using h
    · rintro ⟨k, hk⟩ W _
      rw [subspaceDeg_of_balanced hr hk W]
      have hdeg : bundleDeg a = (r : ℤ) * k := by
        unfold bundleDeg; simp [hk]
      rw [hdeg]
      linarith
  · -- IsSubsetSemistable a ↔ IsBalanced a
    constructor
    · intro hss
      refine balanced_of_le_avg hr (fun j => ?_)
      have h := hss {j} (Finset.singleton_nonempty j)
      simpa using h
    · rintro ⟨k, hk⟩ S _
      have hdeg : bundleDeg a = (r : ℤ) * k := by
        unfold bundleDeg; simp [hk]
      rw [hdeg]
      simp [hk]
      linarith
  · -- IsBalanced a ↔ ∀ b, bundleDeg a < r * b → h0Dim (a - b) = 0
    constructor
    · rintro ⟨k, hk⟩ b hb
      have hdeg : bundleDeg a = (r : ℤ) * k := by
        unfold bundleDeg; simp [hk]
      have hkb : k < b := by
        rw [hdeg] at hb
        have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
        nlinarith
      unfold h0Dim
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have : a j - b + 1 ≤ 0 := by rw [hk j]; omega
      exact max_eq_left this
    · intro hh0
      refine balanced_of_le_avg hr (fun j => ?_)
      by_contra hlt
      push_neg at hlt
      -- Take b = bundleDeg a / r + 1; then r * b > bundleDeg a and a j ≥ b.
      set b : ℤ := bundleDeg a / (r : ℤ) + 1
      have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
      have hb_gt : bundleDeg a < (r : ℤ) * b := by
        have hdm := Int.emod_lt_of_pos (bundleDeg a) hr'
        have hdiv := Int.mul_ediv_add_emod (bundleDeg a) (r : ℤ)
        dsimp only [b]
        linarith
      have hle_aj : b ≤ a j := by
        have hdiv := Int.mul_ediv_add_emod (bundleDeg a) (r : ℤ)
        have hmod : 0 ≤ bundleDeg a % (r : ℤ) := Int.emod_nonneg _ hr'.ne'
        have : bundleDeg a / (r : ℤ) < a j := by nlinarith
        dsimp only [b]
        omega
      have hzero := hh0 b hb_gt
      unfold h0Dim at hzero
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)), (0 : ℤ) ≤ max 0 (a i - b + 1) :=
        fun _ _ => le_max_left _ _
      have hj_zero : max 0 (a j - b + 1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero j (Finset.mem_univ j)
      have : a j - b + 1 ≤ 0 := max_eq_left_iff.mp hj_zero
      omega
  · -- Balanced consequences: divisibility and exact slope equality
    rintro ⟨k, hk⟩
    have hdeg : bundleDeg a = (r : ℤ) * k := by
      unfold bundleDeg; simp [hk]
    refine ⟨⟨k, hdeg⟩, ?_, ?_⟩
    · intro d degE heq
      rw [← heq]
      exact ⟨k, hdeg⟩
    · intro W
      rw [subspaceDeg_of_balanced hr hk W, hdeg]
      ring
