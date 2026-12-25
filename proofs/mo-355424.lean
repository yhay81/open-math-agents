import OMAStatements.S_mo_355424
import Mathlib

open OMA.S_mo_355424 Cardinal Ordinal

theorem OMA.solution : type_of% @OMA.S_mo_355424.main := by
  have hpart1 : ∀ (ι : Type) [LinearOrder ι] (f : ι → W → W), StrongChain f →
      (∀ A : Set W, A.Infinite → Function.Injective (fun (i : ι) (a : A) => f i a)) ∧
      Cardinal.mk ι ≤ continuum := by
    intro ι _ f hf
    have hinj : ∀ A : Set W, A.Infinite → Function.Injective (fun (i : ι) (a : A) => f i a) := by
      intro A hA i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfin : {x : W | ¬ f i x < f j x}.Finite := hf i j hlt
        obtain ⟨a, haA, han⟩ := (hA.diff hfin).nonempty
        have hlt_a : f i a < f j a := not_not.mp han
        have heq_a : f i a = f j a := congr_fun hij ⟨a, haA⟩
        exact lt_irrefl _ (heq_a ▸ hlt_a)
      · have hfin : {x : W | ¬ f j x < f i x}.Finite := hf j i hgt
        obtain ⟨a, haA, han⟩ := (hA.diff hfin).nonempty
        have hlt_a : f j a < f i a := not_not.mp han
        have heq_a : f i a = f j a := congr_fun hij ⟨a, haA⟩
        exact lt_irrefl _ (heq_a ▸ hlt_a)
    refine ⟨hinj, ?_⟩
    have hW_inf : Infinite W := by
      have hcard : Cardinal.mk W = aleph 1 := Cardinal.mk_ord_toType (aleph 1)
      have hge : ℵ₀ ≤ Cardinal.mk W := by
        rw [hcard]
        exact (aleph0_lt_aleph_one).le
      exact Cardinal.infinite_iff.mpr hge
    let emb : ℕ ↪ W := Infinite.natEmbedding W
    let A : Set W := Set.range emb
    have hA_inf : A.Infinite := Set.infinite_range_of_injective emb.injective
    have hA_cnt : A.Countable := Set.countable_range emb
    have hA_card : Cardinal.mk A ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hA_cnt
    have hW_card : Cardinal.mk W = aleph 1 := Cardinal.mk_ord_toType (aleph 1)
    have hA1_le_c : aleph 1 ≤ continuum := by
      have hsucc : Order.succ (ℵ₀ : Cardinal.{0}) = aleph 1 := by
        rw [← Cardinal.aleph_zero, ← Cardinal.aleph_succ]
        congr 1; simp [Order.succ_eq_add_one]
      rw [← hsucc, Order.succ_le_iff, ← Cardinal.two_power_aleph0]
      exact Cardinal.cantor ℵ₀
    have hle_fun : Cardinal.mk ι ≤ Cardinal.mk (A → W) :=
      Cardinal.mk_le_of_injective (hinj A hA_inf)
    calc Cardinal.mk ι ≤ Cardinal.mk (A → W) := hle_fun
      _ = Cardinal.mk W ^ Cardinal.mk A := by simp [Cardinal.mk_arrow]
      _ ≤ continuum ^ ℵ₀ := by
        rw [hW_card]
        exact (Cardinal.power_le_power_right hA1_le_c).trans
          (Cardinal.power_le_power_left (by
            have hpos : (0 : Cardinal.{0}) < continuum := lt_of_lt_of_le (by simp) hA1_le_c
            exact hpos.ne') hA_card)
      _ = continuum := by
        rw [Cardinal.two_power_aleph0.symm, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  refine ⟨hpart1, ?_, ?_⟩
  · intro f hf
    have hle := (hpart1 (aleph 3 : Cardinal.{0}).ord.ToType f hf).2
    rwa [Cardinal.mk_ord_toType] at hle
  · refine ⟨fun i _ => i, fun i j hij => ?_⟩
    have hemp : {x : W | ¬ i < j} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h hij
    rw [hemp]
    exact Set.finite_empty
