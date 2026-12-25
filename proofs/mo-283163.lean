import OMAStatements.S_mo_283163
import Mathlib

open OMA.S_mo_283163

theorem OMA.solution : type_of% @OMA.S_mo_283163.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · intro p
      simp only [activePairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range]
      omega
    · induction t with
      | zero => decide
      | succ m ih =>
        let anti : Finset (ℕ × ℕ) := (Finset.range (m + 2)).image (fun a => (a, m + 1 - a))
        have hanti_mem : ∀ p : ℕ × ℕ, p ∈ anti ↔ p.1 + p.2 = m + 1 := by
          intro ⟨a, b⟩
          simp only [anti, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
          constructor
          · rintro ⟨k, hk, rfl, rfl⟩; omega
          · intro h; exact ⟨a, by omega, rfl, by omega⟩
        have hanti_card : anti.card = m + 2 := by
          have hinj : Function.Injective (fun a : ℕ => (a, m + 1 - a)) :=
            fun a₁ a₂ h => congrArg Prod.fst h
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        have hstep : activePairs (m + 1) = activePairs m ∪ anti := by
          ext ⟨a, b⟩
          simp only [activePairs, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
            Finset.mem_product, Finset.mem_range, hanti_mem]
          omega
        have hdisj : Disjoint (activePairs m) anti := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          simp only [activePairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
            Finset.mem_range] at h1
          rw [hanti_mem] at h2
          omega
        rw [hstep, Finset.card_union_of_disjoint hdisj, hanti_card]
        linarith
  · intro R _ M _ _ hconn t
    have hbij : Function.Bijective (dsToPi (R := R) (fun p : ℕ × ℕ => M p.1 p.2 t)) := by
      constructor
      · intro f g hfg
        ext p
        exact congrFun hfg p
      · intro x
        classical
        let f : DirectSum (ℕ × ℕ) (fun p : ℕ × ℕ => M p.1 p.2 t) :=
          DFinsupp.mk (activePairs t) (fun p => x p.1)
        refine ⟨f, funext fun p => ?_⟩
        change f p = x p
        by_cases hp : p ∈ activePairs t
        · simp [f, hp]
        · have hlt : t < p.1 + p.2 := by
            simp only [activePairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
              Finset.mem_range] at hp
            omega
          have : Subsingleton (M p.1 p.2 t) := hconn p.1 p.2 t hlt
          exact Subsingleton.elim _ _
    exact ⟨hbij, ⟨LinearEquiv.ofBijective _ hbij⟩⟩
  · intro R _ N _ _ hconn t
    constructor
    · intro f g hfg
      ext n
      exact congrFun hfg n
    · intro x
      classical
      let f : DirectSum ℕ (fun n : ℕ => N n t) :=
        DFinsupp.mk (Finset.range (t + 1)) (fun n => x n.1)
      refine ⟨f, funext fun n => ?_⟩
      change f n = x n
      by_cases hn : n ∈ Finset.range (t + 1)
      · simp [f, hn]
      · have hlt : t < n := by
          rw [Finset.mem_range] at hn; omega
        have : Subsingleton (N n t) := hconn n t hlt
        exact Subsingleton.elim _ _
  · intro hsurj
    obtain ⟨f, hf⟩ := hsurj (fun _ => (1 : ℤ))
    have hmem : ∀ n : ℕ, (n, 0) ∈ f.support := fun n => by
      rw [DFinsupp.mem_support_toFun]
      have h := congrFun hf (n, 0)
      change f (n, 0) = 1 at h
      omega
    have hsub : Set.range (fun n : ℕ => (n, 0)) ⊆ (f.support : Set (ℕ × ℕ)) := by
      rintro _ ⟨n, rfl⟩
      exact hmem n
    have hinj : Function.Injective (fun n : ℕ => (n, 0)) := fun a b h => by
      simpa using congrArg Prod.fst h
    exact Set.infinite_range_of_injective hinj (f.support.finite_toSet.subset hsub)