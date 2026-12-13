import OMAStatements.S_mo_486425
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

open OMA.S_mo_486425 Filter

theorem OMA.solution : type_of% @OMA.S_mo_486425.main := by
  constructor
  · intro N K k hKN M lam f hanti hsupp htail
    unfold kPointSum topKPointSum
    symm
    refine Finset.sum_subset ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact hτ.1
    · intro τ hτ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ hnot
      have hex : ∃ r : Fin k, K ≤ (τ r).val := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hτ, hall⟩
      obtain ⟨r, hr⟩ := hex
      refine hsupp (fun r => lam (τ r)) ⟨r, ?_⟩
      have hle : lam (τ r) ≤ lam ⟨K, hKN⟩ := hanti (Fin.mk_le_mk.mpr hr)
      exact lt_of_le_of_lt hle htail
  · intro E_full E_trunc L_trunc L hconv hL hunif
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hunif (ε / 3) (by linarith)
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨K₂, hK₂⟩ := hL (ε / 3) (by linarith)
    let K := max K₁ K₂
    have hK_ge1 : K₁ ≤ K := le_max_left K₁ K₂
    have hK_ge2 : K₂ ≤ K := le_max_right K₁ K₂
    have hconvK := hconv K
    rw [Metric.tendsto_atTop] at hconvK
    obtain ⟨N₀, hN₀⟩ := hconvK (ε / 3) (by linarith)
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : |E_full n - E_trunc K n| ≤ ε / 3 := hK₁ K hK_ge1 n
    have h2 : |E_trunc K n - L_trunc K| < ε / 3 := by
      simpa [Real.dist_eq] using hN₀ n hn
    have h3 : |L_trunc K - L| < ε / 3 := by
      simpa [Real.dist_eq] using hK₂ K hK_ge2
    have htri : |E_full n - L| ≤
        |E_full n - E_trunc K n| + |E_trunc K n - L_trunc K| + |L_trunc K - L| := by
      calc
        |E_full n - L|
          = |(E_full n - E_trunc K n) + ((E_trunc K n - L_trunc K) + (L_trunc K - L))| := by
            congr 1; ring
        _ ≤ |E_full n - E_trunc K n| + |(E_trunc K n - L_trunc K) + (L_trunc K - L)| :=
            abs_add_le _ _
        _ ≤ |E_full n - E_trunc K n| + (|E_trunc K n - L_trunc K| + |L_trunc K - L|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = |E_full n - E_trunc K n| + |E_trunc K n - L_trunc K| + |L_trunc K - L| := by ring
    linarith
