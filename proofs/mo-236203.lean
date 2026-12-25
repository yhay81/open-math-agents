import OMAStatements.S_mo_236203
import Mathlib

open OMA.S_mo_236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  let cnt : (ℕ → ℕ) → ℕ → ℕ → ℕ := fun g m v =>
    ((Finset.Icc 1 m).filter (fun x => g x = v)).card
  have hcnt_pos : ∀ g m, 1 ≤ m → Pos g m = cnt g m (g m) := fun _ _ _ => rfl
  have hcnt_succ_eq : ∀ g m v, g (m + 1) = v → cnt g (m + 1) v = cnt g m v + 1 := by
    intro g m v hv
    unfold cnt
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hcnt_succ_ne : ∀ g m v, g (m + 1) ≠ v → cnt g (m + 1) v = cnt g m v := by
    intro g m v hv
    unfold cnt
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.filter_insert, if_neg hv]
  have hpos_bij : ∀ (g : ℕ → ℕ) (m v : ℕ),
      ((Finset.Icc 1 m).filter (fun x => g x = v)).image (Pos g) = Finset.Icc 1 (cnt g m v) := by
    intro g m v
    induction m with
    | zero => simp [cnt]
    | succ m ih =>
      have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      by_cases hgm : g (m + 1) = v
      · rw [hcnt_succ_eq g m v hgm, hI, Finset.filter_insert, if_pos hgm, Finset.image_insert, ih]
        have hp : Pos g (m + 1) = cnt g m v + 1 := by
          rw [hcnt_pos g (m + 1) (by omega), hgm, hcnt_succ_eq g m v hgm]
        rw [hp]
        ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      · rw [hcnt_succ_ne g m v hgm, hI, Finset.filter_insert, if_neg hgm, ih]
  have hpos_inj : ∀ (g : ℕ → ℕ) (m v : ℕ),
      Set.InjOn (Pos g) ((Finset.Icc 1 m).filter (fun x => g x = v) : Set ℕ) := by
    intro g m v x hx y hy hxy
    have hfx : g x = v := (Finset.mem_filter.mp hx).2
    have hfy : g y = v := (Finset.mem_filter.mp hy).2
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : (Finset.Icc 1 x).filter (fun z => g z = v) ⊂ (Finset.Icc 1 y).filter (fun z => g z = v) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, le_rfl⟩, hfy⟩,
            fun h => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega⟩
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2 (le_of_lt hlt)⟩,
            (Finset.mem_filter.mp hz).2⟩
      have := Finset.card_lt_card hss
      rw [hcnt_pos g x hx1, hcnt_pos g y hy1, hfx, hfy] at hxy
      unfold cnt at hxy
      omega
    · have hss : (Finset.Icc 1 y).filter (fun z => g z = v) ⊂ (Finset.Icc 1 x).filter (fun z => g z = v) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, le_rfl⟩, hfx⟩,
            fun h => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega⟩
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2 (le_of_lt hgt)⟩,
            (Finset.mem_filter.mp hz).2⟩
      have := Finset.card_lt_card hss
      rw [hcnt_pos g x hx1, hcnt_pos g y hy1, hfx, hfy] at hxy
      unfold cnt at hxy
      omega
  have hcnt_pos_eq : ∀ (g : ℕ → ℕ) (m k : ℕ), 1 ≤ k →
      cnt (Pos g) m k = (((Finset.Icc 1 m).image g).filter (fun v => k ≤ cnt g m v)).card := by
    intro g m k hk1
    let vals := (Finset.Icc 1 m).image g
    have hpart : (Finset.Icc 1 m).filter (fun x => Pos g x = k) =
        vals.biUnion (fun v => ((Finset.Icc 1 m).filter (fun x => g x = v)).filter (fun x => Pos g x = k)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, vals, Finset.mem_image]
      constructor
      · rintro ⟨hx, hp⟩; exact ⟨g x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, hp⟩
      · rintro ⟨_, _, ⟨hx, _⟩, hp⟩; exact ⟨hx, hp⟩
    have hdisj : Set.PairwiseDisjoint (vals : Set ℕ)
        (fun v => ((Finset.Icc 1 m).filter (fun x => g x = v)).filter (fun x => Pos g x = k)) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2)
    unfold cnt
    rw [hpart, Finset.card_biUnion hdisj]
    have hterm : ∀ v : ℕ,
        (((Finset.Icc 1 m).filter (fun x => g x = v)).filter (fun x => Pos g x = k)).card =
          if k ≤ cnt g m v then 1 else 0 := by
      intro v
      by_cases hk : k ≤ cnt g m v
      · rw [if_pos hk]
        have hkmem : k ∈ Finset.Icc 1 (cnt g m v) := Finset.mem_Icc.mpr ⟨hk1, hk⟩
        rw [← hpos_bij g m v, Finset.mem_image] at hkmem
        rcases hkmem with ⟨x0, hx0, hpx0⟩
        have huniq : ((Finset.Icc 1 m).filter (fun x => g x = v)).filter (fun x => Pos g x = k) = {x0} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, hpy⟩
            exact hpos_inj g m v (Finset.mem_coe.mpr (Finset.mem_filter.mpr hy)) (Finset.mem_coe.mpr hx0) (hpy.trans hpx0.symm)
          · rintro rfl; exact ⟨Finset.mem_filter.mp hx0, hpx0⟩
        rw [huniq, Finset.card_singleton]
      · rw [if_neg hk]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxv, hpx⟩
        have : k ∈ Finset.Icc 1 (cnt g m v) := by
          rw [← hpos_bij g m v]; exact Finset.mem_image.mpr ⟨x, hxv, hpx⟩
        exact hk (Finset.mem_Icc.mp this).2
    simp_rw [hterm]
    rw [Finset.sum_boole, Nat.cast_id]
  have hcnt_pos_mono : ∀ (g : ℕ → ℕ) (m k₁ k₂ : ℕ), 1 ≤ k₁ → k₁ ≤ k₂ →
      cnt (Pos g) m k₂ ≤ cnt (Pos g) m k₁ := by
    intro g m k₁ k₂ hk1 hle
    rw [hcnt_pos_eq g m k₁ hk1, hcnt_pos_eq g m k₂ (by omega)]
    apply Finset.card_le_card
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvi, hcv⟩
    exact Finset.mem_filter.mpr ⟨hvi, le_trans hle hcv⟩
  let k0 := Pos f n
  let p := Pos (Pos f) n
  have hk0_eq : k0 = cnt f n (f n) := hcnt_pos f n hn
  have hk0_pos : 1 ≤ k0 := by
    rw [hk0_eq]
    exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩⟩
  have hk0_le_n : k0 ≤ n := by
    rw [hk0_eq]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hp_eq : p = cnt (Pos f) n k0 := hcnt_pos (Pos f) n hn
  have hp_pos : 1 ≤ p := by
    rw [hp_eq]
    exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩⟩
  have hiff : ∀ k : ℕ, 1 ≤ k → (p ≤ cnt (Pos f) n k ↔ k ≤ k0) := by
    intro k hk1
    constructor
    · intro hle
      by_contra hgt
      have hgt' : k0 < k := by omega
      have hnm1 : n = (n - 1) + 1 := by omega
      have hlt_step : cnt (Pos f) n k < p := by
        rw [hp_eq]
        have heq1 : cnt (Pos f) n k = cnt (Pos f) (n - 1) k := by
          conv_lhs => rw [hnm1]
          apply hcnt_succ_ne (Pos f) (n - 1) k
          rw [← hnm1]; exact ne_of_lt hgt'
        have heq2 : cnt (Pos f) n k0 = cnt (Pos f) (n - 1) k0 + 1 := by
          conv_lhs => rw [hnm1]
          apply hcnt_succ_eq (Pos f) (n - 1) k0
          rw [← hnm1]
        have hmono := hcnt_pos_mono f (n - 1) k0 k hk0_pos (le_of_lt hgt')
        omega
      omega
    · intro hle
      rw [hp_eq]
      exact hcnt_pos_mono f n k k0 hk1 hle
  have hfinal : cnt (Pos (Pos f)) n p = k0 := by
    rw [hcnt_pos_eq (Pos f) n p hp_pos]
    have hset : ((Finset.Icc 1 n).image (Pos f)).filter (fun k => p ≤ cnt (Pos f) n k) =
        Finset.Icc 1 k0 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hkimg, hpk⟩
        rcases Finset.mem_image.mp hkimg with ⟨x, hx, rfl⟩
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        have hpx1 : 1 ≤ Pos f x :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, le_rfl⟩, rfl⟩⟩
        exact ⟨hpx1, (hiff (Pos f x) hpx1).mp hpk⟩
      · rintro ⟨hk1, hkle⟩
        refine ⟨?_, (hiff k hk1).mpr hkle⟩
        have : k ∈ ((Finset.Icc 1 n).filter (fun x => f x = f n)).image (Pos f) := by
          rw [hpos_bij f n (f n), ← hk0_eq]
          exact Finset.mem_Icc.mpr ⟨hk1, hkle⟩
        exact Finset.image_subset_image (Finset.filter_subset _ _) this
    rw [hset, Nat.card_Icc]
    omega
  rw [hcnt_pos (Pos (Pos f)) n hn]
  exact hfinal
