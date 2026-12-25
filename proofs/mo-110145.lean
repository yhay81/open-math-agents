import OMAStatements.S_mo_110145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110145.main := by
  refine ⟨?_, ?_, fun q a N h0 _ h1 ↦ by rw [h0] at h1; linarith⟩
  · intro K _ _ G _ V _ _ _ _ ρ hirr
    have heig_line : ∀ g : G, ∃ μ : K, ∀ v : V, ρ g v = μ • v := by
      intro g
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ g).toLinearMap
      let Eμ : Submodule K V := LinearMap.ker ((ρ g).toLinearMap - μ • LinearMap.id)
      have hinv : ∀ h : G, ∀ v ∈ Eμ, ρ h v ∈ Eμ := by
        intro h v hv
        rw [LinearMap.mem_ker] at hv ⊢
        change ρ g (ρ h v) - μ • ρ h v = 0
        have hcomm : ρ g (ρ h v) = ρ h (ρ g v) := by
          change (ρ g * ρ h) v = (ρ h * ρ g) v
          rw [← map_mul, mul_comm, map_mul]
        rw [hcomm, ← map_smul, ← map_sub]
        change ρ h ((ρ g).toLinearMap v - μ • v) = 0
        rw [show (ρ g).toLinearMap v - μ • v = 0 from hv, map_zero]
      have hne_bot : Eμ ≠ ⊥ := by
        intro hbot
        obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
        have hmem : v ∈ Eμ := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          exact Module.End.mem_genEigenspace_one.mp hv.1
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv.2 hmem
      have htop : Eμ = ⊤ := (hirr Eμ hinv).resolve_left hne_bot
      refine ⟨μ, fun v ↦ ?_⟩
      have hv : v ∈ Eμ := by rw [htop]; trivial
      exact sub_eq_zero.mp (by simpa [Eμ] using hv)
    obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
    let L : Submodule K V := Submodule.span K {v0}
    have hL_inv : ∀ g : G, ∀ v ∈ L, ρ g v ∈ L := by
      intro g v hv
      obtain ⟨μ, hμ⟩ := heig_line g
      rw [hμ v]
      exact Submodule.smul_mem L μ hv
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      have : v0 ∈ L := Submodule.subset_span (Set.mem_singleton v0)
      rw [hbot, Submodule.mem_bot] at this
      exact hv0 this
    have hL_top : L = ⊤ := (hirr L hL_inv).resolve_left hL_ne
    rw [← finrank_top K V, ← hL_top, finrank_span_singleton hv0]
  · intro k G d h1 hsum
    have hpart : Finset.univ.filter (fun i : Fin k ↦ d i = 1) ∪
        Finset.univ.filter (fun i : Fin k ↦ 2 ≤ d i) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := h1 i; omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k ↦ d i = 1))
        (Finset.univ.filter (fun i : Fin k ↦ 2 ≤ d i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h_eq h_ge; omega
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ d i = 1), (d i) ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ d i), (d i) ^ 2 = G := by
      rw [← Finset.sum_union hdisj, hpart, hsum]
    have hones : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ d i = 1), (d i) ^ 2 =
        (Finset.univ.filter (fun i : Fin k ↦ d i = 1)).card := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ d i = 1), (d i) ^ 2
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin k ↦ d i = 1), 1 :=
            Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        _ = (Finset.univ.filter (fun i : Fin k ↦ d i = 1)).card := by simp
    rw [hones] at hsplit
    refine ⟨hsplit, ?_⟩
    constructor
    · intro h0
      have hemp : Finset.univ.filter (fun i : Fin k ↦ 2 ≤ d i) = ∅ :=
        Finset.card_eq_zero.mp h0
      rw [hemp, Finset.sum_empty, add_zero] at hsplit
      exact hsplit
    · intro heq
      have hs0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ d i), (d i) ^ 2 = 0 := by omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hterm := (Finset.sum_eq_zero_iff.mp hs0) i hi
      have hge := (Finset.mem_filter.mp hi).2
      nlinarith
