import OMAStatements.S_mo_418731
import Mathlib

private lemma ev_ge (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) (k : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), k ≤ n := by
  rcases U.le_cofinite_or_eq_pure with h | ⟨a, ha⟩
  · rw [Nat.cofinite_eq_atTop] at h
    exact h (Filter.eventually_ge_atTop k)
  · exact absurd (by rw [ha]; exact Filter.mem_pure.2 rfl) (hU a)

private lemma key (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) (P : ℕ → Prop) :
    Set.Infinite {n : ℕ | P n} ↔
      ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧ x.LiftPred P := by
  constructor
  · intro h
    have hg : ∀ k : ℕ, ∃ n, P n ∧ k < n := fun k => by
      obtain ⟨n, hn, hk⟩ := h.exists_gt k
      exact ⟨n, hn, hk⟩
    choose g hgP hgk using hg
    refine ⟨((g : ℕ → ℕ) : (U : Filter ℕ).Germ ℕ), fun k => ?_, ?_⟩
    · change ((fun _ => k : ℕ → ℕ) : (U : Filter ℕ).Germ ℕ) < (g : (U : Filter ℕ).Germ ℕ)
      rw [Filter.Germ.coe_lt]
      filter_upwards [ev_ge U hU k] with n hn
      exact lt_of_le_of_lt hn (hgk n)
    · exact Filter.Germ.liftPred_coe.2 (Filter.Eventually.of_forall hgP)
  · rintro ⟨x, hx, hP⟩ hfin
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have h1 := hx M
    change ((fun _ => M : ℕ → ℕ) : (U : Filter ℕ).Germ ℕ) < (g : (U : Filter ℕ).Germ ℕ) at h1
    rw [Filter.Germ.coe_lt] at h1
    have h2 : ∀ᶠ n in (U : Filter ℕ), P (g n) := Filter.Germ.liftPred_coe.1 hP
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact absurd (hM hn2) (not_le.2 hn1)

theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U hU
  exact ⟨key U hU _, key U hU _⟩
