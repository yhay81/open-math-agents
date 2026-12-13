import OMAStatements.S_mo_435668
import Mathlib

open OMA.S_mo_435668

namespace OMA_Helpers

private def prefixList (f : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun k : Fin n => f k)

private lemma prefixList_length (f : ℕ → Bool) (n : ℕ) :
    (prefixList f n).length = n := by
  simp [prefixList]

private lemma prefixList_injective (f : ℕ → Bool) :
    Function.Injective (prefixList f) := by
  intro m n h
  have := congrArg List.length h
  simpa [prefixList] using this

private def prefixSet (f : ℕ → Bool) : Set (List Bool) :=
  Set.range (prefixList f)

private lemma prefixSet_inter_finite {f g : ℕ → Bool} (hfg : f ≠ g) :
    (prefixSet f ∩ prefixSet g).Finite := by
  have hex : ∃ k : ℕ, f k ≠ g k := by
    by_contra hall
    push Not at hall
    exact hfg (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hsub : prefixSet f ∩ prefixSet g ⊆ (fun n : Fin (k + 1) => prefixList f n) '' Set.univ := by
    rintro l ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    have hlen : n = m := by
      have := congrArg List.length hm
      simpa [prefixList] using this.symm
    subst hlen
    have hnk : n < k + 1 := by
      by_contra hge
      push Not at hge
      have hkn : k < n := by omega
      have hget : (prefixList f n)[k]'(by simp [prefixList, hkn]) =
          (prefixList g n)[k]'(by simp [prefixList, hkn]) := by
        simp [hm]
      simp [prefixList] at hget
      exact hk hget
    exact ⟨⟨n, hnk⟩, trivial, rfl⟩
  exact (Set.toFinite _).subset hsub

private structure ADCond {α : Type} (X : Set α) where
  s : Finset (List Bool)
  F : Finset α
  hF : ∀ i ∈ F, i ∈ X

private def adLe {α : Type} (e : α → ℕ → Bool) {X : Set α} (q p : ADCond X) : Prop :=
  p.s ⊆ q.s ∧ p.F ⊆ q.F ∧ ∀ i ∈ p.F, ∀ x ∈ q.s, x ∉ p.s → x ∉ prefixSet (e i)

private def adPartialOrder {α : Type} (e : α → ℕ → Bool) (X : Set α) :
    PartialOrder (ADCond X) where
  le := adLe e
  le_refl p := ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ _ h1 h2 => absurd h1 h2⟩
  le_trans r q p hrq hqp := by
    refine ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun i hip x hxr hxnp => ?_⟩
    by_cases hxq : x ∈ q.s
    · exact hqp.2.2 i hip x hxq hxnp
    · exact hrq.2.2 i (hqp.2.1 hip) x hxr hxq
  le_antisymm p q hpq hqp := by
    cases p
    cases q
    simp only [ADCond.mk.injEq]
    exact ⟨Finset.Subset.antisymm hqp.1 hpq.1, Finset.Subset.antisymm hqp.2.1 hpq.2.1⟩

private lemma ad_isCCC {α : Type} (e : α → ℕ → Bool) (X : Set α) :
    @IsCCC (ADCond X) (adPartialOrder e X) := by
  classical
  let _ : PartialOrder (ADCond X) := adPartialOrder e X
  intro A hA
  have hinj : Function.Injective (fun p : A => p.1.s) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
    have hps : p.s = q.s := heq
    apply Subtype.ext
    by_contra hne
    let r : ADCond X := ⟨p.s, p.F ∪ q.F, fun i hi => by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact p.hF i hi
      · exact q.hF i hi⟩
    have hrp : adLe e r p := ⟨Finset.Subset.rfl, Finset.subset_union_left,
      fun _ _ _ h1 h2 => absurd h1 h2⟩
    have hrq : adLe e r q := ⟨by change q.s ⊆ p.s; rw [hps], Finset.subset_union_right,
      fun _ _ _ h1 h2 => absurd (by change _ ∈ p.s at h1; rwa [hps] at h1) h2⟩
    exact hA p hp q hq hne ⟨r, hrp, hrq⟩
  have : Countable A := hinj.countable
  exact Set.to_countable A

private lemma exists_coding_set {α : Type} (hMA : MartinsAxiom)
    (hinf : Cardinal.aleph0 ≤ Cardinal.mk α)
    (hlt : Cardinal.mk α < (2 : Cardinal.{0}) ^ Cardinal.aleph0)
    (e : α → ℕ → Bool) (he : Function.Injective e) (X : Set α) :
    ∃ S : Set (List Bool), ∀ i : α, i ∈ X ↔ (S ∩ prefixSet (e i)).Finite := by
  classical
  let _ : PartialOrder (ADCond X) := adPartialOrder e X
  let ι : Type := α ⊕ (α × ℕ)
  have hι : Cardinal.mk ι < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
    have hmul : Cardinal.mk (α × ℕ) = Cardinal.mk α := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_denumerable ℕ]
      exact Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero
    have hsum : Cardinal.mk ι = Cardinal.mk α := by
      change Cardinal.mk (α ⊕ (α × ℕ)) = Cardinal.mk α
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hmul]
      exact Cardinal.add_eq_left hinf le_rfl
    rw [hsum]
    exact hlt
  let D : ι → Set (ADCond X) := fun idx =>
    match idx with
    | Sum.inl i => if i ∈ X then {p : ADCond X | i ∈ p.F} else Set.univ
    | Sum.inr (i, n) =>
      if i ∉ X then {p : ADCond X | ∃ x ∈ p.s, x ∈ prefixSet (e i) ∧ n ≤ x.length} else Set.univ
  have hD : ∀ idx : ι, IsDense (D idx) := by
    intro idx p
    rcases idx with i | ⟨i, n⟩
    · dsimp only [D]
      by_cases hi : i ∈ X
      · simp only [hi, ↓reduceIte]
        let q : ADCond X := ⟨p.s, insert i p.F, fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hi
          · exact p.hF j hj⟩
        exact ⟨q, Finset.mem_insert_self i p.F,
          ⟨Finset.Subset.rfl, Finset.subset_insert i p.F, fun _ _ _ h1 h2 => absurd h1 h2⟩⟩
      · simp only [hi, ↓reduceIte]
        exact ⟨p, trivial, le_rfl⟩
    · dsimp only [D]
      by_cases hi : i ∉ X
      · simp only [hi]
        let bad : Set (List Bool) := ⋃ j ∈ p.F, (prefixSet (e i) ∩ prefixSet (e j))
        have hbad_fin : bad.Finite := by
          refine p.F.finite_toSet.biUnion fun j hj => ?_
          have hij : i ≠ j := fun h => hi (h ▸ p.hF j hj)
          exact prefixSet_inter_finite (he.ne hij)
        let tail : Set (List Bool) := Set.range (fun m : ℕ => prefixList (e i) (m + n))
        have htail_inf : tail.Infinite := by
          refine Set.infinite_range_of_injective fun m₁ m₂ hm => ?_
          have := prefixList_injective (e i) hm
          omega
        obtain ⟨x, ⟨m, rfl⟩, hxnot⟩ := (htail_inf.sdiff hbad_fin).nonempty
        let q : ADCond X := ⟨insert (prefixList (e i) (m + n)) p.s, p.F, p.hF⟩
        refine ⟨q, ⟨prefixList (e i) (m + n), Finset.mem_insert_self _ _,
          ⟨m + n, rfl⟩, by simp [prefixList]⟩, ?_⟩
        refine ⟨Finset.subset_insert _ _, Finset.Subset.rfl, fun j hj y hyq hynp => ?_⟩
        rcases Finset.mem_insert.mp hyq with rfl | hyp
        · intro hyj
          exact hxnot (Set.mem_biUnion hj ⟨⟨m + n, rfl⟩, hyj⟩)
        · exact absurd hyp hynp
      · simp only [hi, ↓reduceIte]
        exact ⟨p, trivial, le_rfl⟩
  obtain ⟨G, hG, hGmeet⟩ := hMA (ADCond X) (ad_isCCC e X) ι hι D hD
  let S : Set (List Bool) := {x : List Bool | ∃ p ∈ G, x ∈ p.s}
  refine ⟨S, fun i => ⟨fun hi => ?_, fun hfin => ?_⟩⟩
  · obtain ⟨p₀, hp₀G, hp₀D⟩ := hGmeet (Sum.inl i)
    simp only [D, hi, ↓reduceIte] at hp₀D
    have hsub : S ∩ prefixSet (e i) ⊆ (p₀.s : Set (List Bool)) := by
      rintro x ⟨⟨p, hpG, hxp⟩, hxei⟩
      obtain ⟨r, _, hrp₀, hrp⟩ := hG.2.1 p₀ hp₀G p hpG
      by_contra hxn
      exact hrp₀.2.2 i hp₀D x (hrp.1 hxp) hxn hxei
    exact p₀.s.finite_toSet.subset hsub
  · by_contra hi
    have hbdd : ∃ N : ℕ, ∀ x ∈ S ∩ prefixSet (e i), x.length < N := by
      let lenSet : Set ℕ := List.length '' (S ∩ prefixSet (e i))
      have hlen_fin : lenSet.Finite := hfin.image List.length
      obtain ⟨M, hM⟩ := hlen_fin.bddAbove
      exact ⟨M + 1, fun x hx => Nat.lt_succ_of_le (hM ⟨x, hx, rfl⟩)⟩
    obtain ⟨N, hN⟩ := hbdd
    obtain ⟨p, hpG, hpD⟩ := hGmeet (Sum.inr (i, N))
    simp only [D, hi] at hpD
    obtain ⟨x, hxp, hxei, hlen⟩ := hpD
    have hltN := hN x ⟨⟨p, hpG, hxp⟩, hxei⟩
    omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro hMA κ hinf hlt
  have hle1 : (2 : Cardinal.{0}) ^ Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ κ :=
    Cardinal.power_le_power_left two_ne_zero hinf
  have hle2 : (2 : Cardinal.{0}) ^ κ ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
    let α : Type := κ.out
    have hα : Cardinal.mk α = κ := Cardinal.mk_out κ
    have hmk_fun : Cardinal.mk (ℕ → Bool) = (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_bool,
        Cardinal.mk_denumerable ℕ, Cardinal.lift_id]
    have hle_fun : Cardinal.mk α ≤ Cardinal.mk (ℕ → Bool) := by
      rw [hα, hmk_fun]
      exact hlt.le
    obtain ⟨e⟩ := hle_fun
    have hcode : ∀ X : Set α, ∃ S : Set (List Bool),
        ∀ i : α, i ∈ X ↔ (S ∩ OMA_Helpers.prefixSet (e i)).Finite := fun X =>
      OMA_Helpers.exists_coding_set hMA (hα ▸ hinf) (hα ▸ hlt) e e.injective X
    choose code hcode_spec using hcode
    have hcode_inj : Function.Injective code := by
      intro X Y hXY
      ext i
      rw [hcode_spec X i, hcode_spec Y i, hXY]
    have hset_le : Cardinal.mk (Set α) ≤ Cardinal.mk (Set (List Bool)) :=
      Cardinal.mk_le_of_injective hcode_inj
    rw [Cardinal.mk_set, Cardinal.mk_set, hα] at hset_le
    exact hset_le.trans (Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0)
  exact le_antisymm hle2 hle1
