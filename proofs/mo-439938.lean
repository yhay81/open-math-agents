import OMAStatements.S_mo_439938
import Mathlib

open OMA.S_mo_439938 Function CategoryTheory

namespace MO439938

private def fOr (φ ψ : Fm) : Fm := .neg (.and (.neg φ) (.neg ψ))
private def fExB (i j : ℕ) (φ : Fm) : Fm := .neg (.ball i j (.neg φ))

@[simp] private lemma sat_or {W : Set ZFSet.{0}} {φ ψ : Fm} {e : ℕ → ZFSet.{0}} :
    Sat W (fOr φ ψ) e ↔ Sat W φ e ∨ Sat W ψ e := by
  simp only [fOr, Sat]; tauto

@[simp] private lemma sat_exB {W : Set ZFSet.{0}} {i j : ℕ} {φ : Fm} {e : ℕ → ZFSet.{0}} :
    Sat W (fExB i j φ) e ↔ ∃ x ∈ W, x ∈ e j ∧ Sat W φ (update e i x) := by
  simp only [fExB, Sat]; push Not; rfl

private lemma empty_mem {W : Set ZFSet.{0}} (hW : InnerModel W) {a : ZFSet.{0}} (ha : a ∈ W) :
    (∅ : ZFSet.{0}) ∈ W := by
  obtain ⟨b, hbW, hb⟩ := hW.sep (.neg (.eq 0 0)) (fun _ => a) (fun _ => ha) a ha
  have heq : b = ∅ := by ext x; simp [hb x, Sat]
  exact heq ▸ hbW

private lemma pair_set_mem {W : Set ZFSet.{0}} (hW : InnerModel W) {a b : ZFSet.{0}}
    (ha : a ∈ W) (hb : b ∈ W) : ({a, b} : ZFSet.{0}) ∈ W := by
  obtain ⟨z, hzW, hz⟩ := hW.cover {a, b} fun y hy => by
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  let e : ℕ → ZFSet.{0} := fun n => if n = 1 then a else if n = 2 then b else a
  obtain ⟨c, hcW, hc⟩ := hW.sep (fOr (.eq 0 1) (.eq 0 2)) e
    (fun n => by dsimp only [e]; split_ifs <;> assumption) z hzW
  have heq : c = {a, b} := by
    ext x; rw [hc x]
    simp only [sat_or, Sat, update_self, update_of_ne (show (1 : ℕ) ≠ 0 by omega),
      update_of_ne (show (2 : ℕ) ≠ 0 by omega), e, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    constructor
    · exact And.right
    · intro h; exact ⟨hz (by simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using h), h⟩
  exact heq ▸ hcW

private lemma sgl_mem {W : Set ZFSet.{0}} (hW : InnerModel W) {a : ZFSet.{0}} (ha : a ∈ W) :
    ({a} : ZFSet.{0}) ∈ W := by
  have := pair_set_mem hW ha ha
  have heq : ({a, a} : ZFSet.{0}) = {a} := by ext x; simp
  exact heq ▸ this

private lemma zpair_mem {W : Set ZFSet.{0}} (hW : InnerModel W) {a b : ZFSet.{0}}
    (ha : a ∈ W) (hb : b ∈ W) : ZFSet.pair a b ∈ W := by
  have h1 := sgl_mem hW ha
  have h2 := pair_set_mem hW ha hb
  exact pair_set_mem hW h1 h2

-- Formula for ZFSet.pair (e a) (e b) = e p, using hW.trans!
private def fIsPair (a b p q r : ℕ) : Fm :=
  .and (.ball q p (fOr (.and (.mem a q) (.ball r q (.eq r a)))
                       (.and (.mem a q) (.and (.mem b q) (.ball r q (fOr (.eq r a) (.eq r b)))))))
       (.and (fExB q p (.and (.mem a q) (.ball r q (.eq r a))))
             (fExB q p (.and (.mem a q) (.and (.mem b q) (.ball r q (fOr (.eq r a) (.eq r b)))))))

private lemma sat_fIsPair {W : Set ZFSet.{0}} (hW : InnerModel W)
    {a b p q r : ℕ} {e : ℕ → ZFSet.{0}} (hpW : e p ∈ W)
    (hqa : q ≠ a) (hqb : q ≠ b) (hqp : q ≠ p)
    (hrq : r ≠ q) (hra : r ≠ a) (hrb : r ≠ b) :
    Sat W (fIsPair a b p q r) e ↔ e p = ZFSet.pair (e a) (e b) := by
  simp only [fIsPair, Sat, sat_or, sat_exB,
    update_of_ne hqa.symm, update_of_ne hqb.symm, update_of_ne hqp.symm,
    update_of_ne hrq.symm, update_of_ne hra.symm, update_of_ne hrb.symm, update_self]
  constructor
  · rintro ⟨hsub, ⟨q1, hq1W, hq1p, ha1, hq1⟩, ⟨q2, hq2W, hq2p, ha2, hb2, hq2⟩⟩
    ext u
    simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    constructor
    · intro hup
      have huW := hW.trans _ hpW u hup
      rcases hsub u huW hup with ⟨hau, honly⟩ | ⟨hau, hbu, honly⟩
      · left; ext v; simp only [ZFSet.mem_singleton]
        exact ⟨fun hv => honly v (hW.trans u huW v hv) hv, fun hv => hv ▸ hau⟩
      · right; ext v; rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
        exact ⟨fun hv => honly v (hW.trans u huW v hv) hv, fun hv => hv.elim (· ▸ hau) (· ▸ hbu)⟩
    · rintro (rfl | rfl)
      · have heq : q1 = {e a} := by
          ext v; simp only [ZFSet.mem_singleton]
          exact ⟨fun hv => hq1 v (hW.trans q1 hq1W v hv) hv, fun hv => hv ▸ ha1⟩
        exact heq ▸ hq1p
      · have heq : q2 = {e a, e b} := by
          ext v; rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
          exact ⟨fun hv => hq2 v (hW.trans q2 hq2W v hv) hv, fun hv => hv.elim (· ▸ ha2) (· ▸ hb2)⟩
        exact heq ▸ hq2p
  · intro heq
    rw [heq]
    have h1W : ({e a} : ZFSet.{0}) ∈ W := hW.trans _ (heq ▸ hpW) _ (by simp [ZFSet.pair])
    have h2W : ({e a, e b} : ZFSet.{0}) ∈ W := hW.trans _ (heq ▸ hpW) _ (by simp [ZFSet.pair])
    refine ⟨?_, ⟨{e a}, h1W, by simp [ZFSet.pair], by simp, fun v _ hv => by simpa using hv⟩,
      ⟨{e a, e b}, h2W, by simp [ZFSet.pair], by simp, by simp, fun v _ hv => by simpa using hv⟩⟩
    intro u _ hu
    simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hu
    rcases hu with rfl | rfl
    · left; exact ⟨by simp, fun v _ hv => by simpa using hv⟩
    · right; exact ⟨by simp, by simp, fun v _ hv => by simpa using hv⟩

private lemma inner_to_cat {W : Set ZFSet.{0}} (hW : InnerModel W) : CatModel W :=
  { toInnerModel := hW
    id_mem := fun x hx => by
      obtain ⟨z, hzW, hz⟩ := hW.cover (graphSet (id : {a // a ∈ x} → {a // a ∈ x})) fun p hp => by
        obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hp
        exact zpair_mem hW (hW.trans x hx a.1 a.2) (hW.trans x hx a.1 a.2)
      let e : ℕ → ZFSet.{0} := fun _ => x
      obtain ⟨b, hbW, hb⟩ := hW.sep (fExB 1 2 (fIsPair 1 1 0 3 4)) e (fun _ => hx) z hzW
      have heq : b = graphSet (id : {a // a ∈ x} → {a // a ∈ x}) := by
        ext p; rw [hb p, graphSet, ZFSet.mem_range]
        constructor
        · rintro ⟨hpz, hsat⟩
          simp only [sat_exB] at hsat
          obtain ⟨a, _, ha, hpair⟩ := hsat
          have hpW := hW.trans z hzW p hpz
          have hpair' := (sat_fIsPair hW (e := update (update e 0 p) 1 a) (by simpa using hpW)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp hpair
          have hpair'' : p = ZFSet.pair a a := by simpa using hpair'
          exact ⟨⟨a, by simpa [e] using ha⟩, hpair''.symm⟩
        · rintro ⟨⟨a, ha⟩, rfl⟩
          have hpz : ZFSet.pair a a ∈ z := hz (ZFSet.mem_range.mpr ⟨⟨a, ha⟩, rfl⟩)
          refine ⟨hpz, ?_⟩
          simp only [sat_exB]
          refine ⟨a, hW.trans x hx a ha, by simpa [e] using ha, ?_⟩
          exact (sat_fIsPair hW (e := update (update e 0 (ZFSet.pair a a)) 1 a)
            (by simpa using hW.trans z hzW _ hpz)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp)
      exact heq ▸ hbW
    comp_mem := fun x hx y hy z hz f g hf hg => by
      obtain ⟨cov, hcovW, hcov⟩ := hW.cover (graphSet (g ∘ f)) fun p hp => by
        obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hp
        exact zpair_mem hW (hW.trans x hx a.1 a.2) (hW.trans z hz _ (g (f a)).2)
      let e : ℕ → ZFSet.{0} := fun n =>
        if n = 5 then x else if n = 6 then y else if n = 7 then graphSet f else if n = 8 then graphSet g else x
      have heW : ∀ n, e n ∈ W := fun n => by dsimp only [e]; split_ifs <;> assumption
      let φ' : Fm := fExB 1 5 (fExB 2 6 (fExB 11 12 (fExB 3 7 (fExB 4 8
        (.and (fIsPair 1 2 3 9 10) (.and (fIsPair 2 11 4 9 10) (fIsPair 1 11 0 9 10)))))))
      let e' : ℕ → ZFSet.{0} := fun n =>
        if n = 5 then x else if n = 6 then y else if n = 7 then graphSet f
        else if n = 8 then graphSet g else if n = 12 then z else x
      have he'W : ∀ n, e' n ∈ W := fun n => by dsimp only [e']; split_ifs <;> assumption
      obtain ⟨b, hbW, hb⟩ := hW.sep φ' e' he'W cov hcovW
      have heq : b = graphSet (g ∘ f) := by
        ext p; rw [hb p, graphSet, ZFSet.mem_range]
        constructor
        · rintro ⟨hpC, hsat⟩
          have hpW := hW.trans cov hcovW p hpC
          simp only [φ', sat_exB, Sat] at hsat
          obtain ⟨a, _, ha, b', _, hb', c, _, hc, p1, hp1W, hp1, p2, hp2W, hp2, h1, h2, h3⟩ := hsat
          have h1' : p1 = ZFSet.pair a b' := by
            have := (sat_fIsPair hW (e := update (update (update (update (update (update e' 0 p) 1 a) 2 b') 11 c) 3 p1) 4 p2)
              (by simpa using hp1W) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h1
            simpa using this
          have h2' : p2 = ZFSet.pair b' c := by
            have := (sat_fIsPair hW (e := update (update (update (update (update (update e' 0 p) 1 a) 2 b') 11 c) 3 p1) 4 p2)
              (by simpa using hp2W) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h2
            simpa using this
          have h3' : p = ZFSet.pair a c := by
            have := (sat_fIsPair hW (e := update (update (update (update (update (update e' 0 p) 1 a) 2 b') 11 c) 3 p1) 4 p2)
              (by simpa using hpW) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h3
            simpa using this
          have hpg1 : ZFSet.pair a b' ∈ graphSet f := by
            have : p1 ∈ graphSet f := by simpa [e'] using hp1
            exact h1' ▸ this
          have hpg2 : ZFSet.pair b' c ∈ graphSet g := by
            have : p2 ∈ graphSet g := by simpa [e'] using hp2
            exact h2' ▸ this
          obtain ⟨a', ha'⟩ := ZFSet.mem_range.mp hpg1
          obtain ⟨b'', hb''⟩ := ZFSet.mem_range.mp hpg2
          obtain ⟨haeq, hbeq1⟩ := ZFSet.pair_injective ha'
          obtain ⟨hbeq2, hceq⟩ := ZFSet.pair_injective hb''
          have hfb : f a' = b'' := Subtype.ext (hbeq1.trans hbeq2.symm)
          refine ⟨a', ?_⟩
          rw [h3', ← haeq, ← hceq]; simp [Function.comp_apply, hfb]
        · rintro ⟨a, rfl⟩
          have hpC : ZFSet.pair a.1 (g (f a)).1 ∈ cov := hcov (ZFSet.mem_range.mpr ⟨a, rfl⟩)
          have hpW := hW.trans cov hcovW _ hpC
          have hp1 : ZFSet.pair a.1 (f a).1 ∈ graphSet f := ZFSet.mem_range.mpr ⟨a, rfl⟩
          have hp2 : ZFSet.pair (f a).1 (g (f a)).1 ∈ graphSet g := ZFSet.mem_range.mpr ⟨f a, rfl⟩
          refine ⟨hpC, ?_⟩
          simp only [φ', sat_exB, Sat]
          refine ⟨a.1, hW.trans x hx _ a.2, by simpa [e'] using a.2,
            (f a).1, hW.trans y hy _ (f a).2, by simpa [e'] using (f a).2,
            (g (f a)).1, hW.trans z hz _ (g (f a)).2, by simpa [e'] using (g (f a)).2,
            ZFSet.pair a.1 (f a).1, hW.trans _ hf _ hp1, by simpa [e'] using hp1,
            ZFSet.pair (f a).1 (g (f a)).1, hW.trans _ hg _ hp2, by simpa [e'] using hp2,
            ?_, ?_, ?_⟩
          · exact (sat_fIsPair hW (by simpa using hW.trans _ hf _ hp1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp)
          · exact (sat_fIsPair hW (by simpa using hW.trans _ hg _ hp2)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp)
          · exact (sat_fIsPair hW (by simpa using hpW)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp)
      exact heq ▸ hbW }

private lemma sep_subset_of_graph {W : Set ZFSet.{0}} (hW : InnerModel W)
    {x y : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W)
    (g : {a // a ∈ x} → {b // b ∈ y}) (hg : graphSet g ∈ W)
    {t : ZFSet.{0}} (ht : t ∈ W) :
    ZFSet.sep (fun a => ∃ ha : a ∈ x, (g ⟨a, ha⟩).1 = t) x ∈ W := by
  let e : ℕ → ZFSet.{0} := fun n => if n = 1 then t else if n = 2 then graphSet g else x
  obtain ⟨b, hbW, hb⟩ := hW.sep (fExB 3 2 (fIsPair 0 1 3 4 5)) e
    (fun n => by dsimp only [e]; split_ifs <;> assumption) x hx
  have heq : b = ZFSet.sep (fun a => ∃ ha : a ∈ x, (g ⟨a, ha⟩).1 = t) x := by
    ext a; rw [hb a, ZFSet.mem_sep]
    refine and_congr_right fun ha => ?_
    simp only [sat_exB]
    constructor
    · rintro ⟨p, hpW, hpg, hpair⟩
      have hp' := (sat_fIsPair hW (e := update (update e 0 a) 3 p) (by simpa using hpW)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp hpair
      have hp'' : p = ZFSet.pair a t := by simpa [e] using hp'
      have hpg' : ZFSet.pair a t ∈ graphSet g := by
        have : p ∈ graphSet g := by simpa [e] using hpg
        exact hp'' ▸ this
      obtain ⟨a', ha'⟩ := ZFSet.mem_range.mp hpg'
      obtain ⟨haeq, hteq⟩ := ZFSet.pair_injective ha'
      have hsub : a' = ⟨a, ha⟩ := Subtype.ext haeq
      exact ⟨ha, by rw [← hteq, hsub]⟩
    · rintro ⟨ha', hgeq⟩
      have hpg : ZFSet.pair a t ∈ graphSet g := ZFSet.mem_range.mpr ⟨⟨a, ha'⟩, by rw [hgeq]⟩
      have hpW := hW.trans _ hg _ hpg
      exact ⟨ZFSet.pair a t, hpW, by simpa [e] using hpg,
        (sat_fIsPair hW (e := update (update e 0 a) 3 (ZFSet.pair a t)) (by simpa using hpW)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp [e])⟩
  exact heq ▸ hbW

private lemma graph_const_mem {W : Set ZFSet.{0}} (hW : InnerModel W)
    {x y : ZFSet.{0}} (hx : x ∈ W) (c : {b // b ∈ y}) (hcW : c.1 ∈ W) :
    graphSet (fun _ : {a // a ∈ x} => c) ∈ W := by
  obtain ⟨z, hzW, hz⟩ := hW.cover (graphSet (fun _ : {a // a ∈ x} => c)) fun p hp => by
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hp
    exact zpair_mem hW (hW.trans x hx a.1 a.2) hcW
  let e : ℕ → ZFSet.{0} := fun n => if n = 2 then x else c.1
  obtain ⟨b, hbW, hb⟩ := hW.sep (fExB 1 2 (fIsPair 1 3 0 4 5)) e
    (fun n => by dsimp only [e]; split_ifs <;> assumption) z hzW
  have heq : b = graphSet (fun _ : {a // a ∈ x} => c) := by
    ext p; rw [hb p, graphSet, ZFSet.mem_range]
    constructor
    · rintro ⟨hpz, hsat⟩
      simp only [sat_exB] at hsat
      obtain ⟨a, _, ha, hpair⟩ := hsat
      have hp' := (sat_fIsPair hW (e := update (update e 0 p) 1 a)
        (by simpa using hW.trans z hzW p hpz)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp hpair
      have hp'' : p = ZFSet.pair a c.1 := by simpa [e] using hp'
      exact ⟨⟨a, by simpa [e] using ha⟩, hp''.symm⟩
    · rintro ⟨a, rfl⟩
      have hpz := hz (ZFSet.mem_range.mpr ⟨a, rfl⟩)
      refine ⟨hpz, ?_⟩
      simp only [sat_exB]
      exact ⟨a.1, hW.trans x hx _ a.2, by simpa [e] using a.2,
        (sat_fIsPair hW (e := update (update e 0 (ZFSet.pair a.1 c.1)) 1 a.1)
          (by simpa using hW.trans z hzW _ hpz)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp [e])⟩
  exact heq ▸ hbW

private lemma exists_ne_indicator {W : Set ZFSet.{0}} (hW : InnerModel W)
    {x y : ZFSet.{0}} (hx : x ∈ W) (b0 : {a // a ∈ x}) (c0 c1 : {b // b ∈ y})
    (hc0W : c0.1 ∈ W) (hc1W : c1.1 ∈ W) :
    ∃ f : {a // a ∈ x} → {b // b ∈ y}, f b0 = c0 ∧ (∀ a, a ≠ b0 → f a = c1) ∧ graphSet f ∈ W := by
  classical
  let f : {a // a ∈ x} → {b // b ∈ y} := fun a => if a = b0 then c0 else c1
  refine ⟨f, by simp [f], fun a h => by simp [f, h], ?_⟩
  obtain ⟨z, hzW, hz⟩ := hW.cover (graphSet f) fun p hp => by
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hp
    refine zpair_mem hW (hW.trans x hx a.1 a.2) ?_
    dsimp only [f]; split_ifs <;> assumption
  let e : ℕ → ZFSet.{0} := fun n => if n = 2 then x else if n = 3 then b0.1 else if n = 4 then c0.1 else c1.1
  have heW : ∀ n, e n ∈ W := fun n => by
    dsimp only [e]; split_ifs <;> first | exact hx | exact hW.trans x hx _ b0.2 | exact hc0W | exact hc1W
  let φ : Fm := fOr (fIsPair 3 4 0 6 7) (fExB 1 2 (.and (.neg (.eq 1 3)) (fIsPair 1 5 0 6 7)))
  obtain ⟨s, hsW, hs⟩ := hW.sep φ e heW z hzW
  have heq : s = graphSet f := by
    ext p; rw [hs p, graphSet, ZFSet.mem_range]
    constructor
    · rintro ⟨hpz, hsat⟩
      have hpW := hW.trans z hzW p hpz
      simp only [φ, sat_or, sat_exB, Sat] at hsat
      rcases hsat with h1 | ⟨a, _, ha, hne, h2⟩
      · have hp' := (sat_fIsPair hW (e := update e 0 p) (by simpa using hpW)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h1
        exact ⟨b0, by simpa [f, e] using hp'.symm⟩
      · have hp' := (sat_fIsPair hW (e := update (update e 0 p) 1 a) (by simpa using hpW)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp h2
        have hne' : a ≠ b0.1 := by simpa [e] using hne
        have hne'' : (⟨a, by simpa [e] using ha⟩ : {a // a ∈ x}) ≠ b0 := fun h => hne' (congr_arg Subtype.val h)
        exact ⟨⟨a, by simpa [e] using ha⟩, by simpa [f, e, hne''] using hp'.symm⟩
    · rintro ⟨a, rfl⟩
      have hpz := hz (ZFSet.mem_range.mpr ⟨a, rfl⟩)
      have hpW := hW.trans z hzW _ hpz
      refine ⟨hpz, ?_⟩
      simp only [φ, sat_or, sat_exB, Sat]
      by_cases hab : a = b0
      · subst hab; left
        exact (sat_fIsPair hW (e := update e 0 (ZFSet.pair a.1 (f a).1)) (by simpa using hpW)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp [f, e])
      · right
        refine ⟨a.1, hW.trans x hx _ a.2, by simpa [e] using a.2,
          by simpa [e] using fun h => hab (Subtype.ext h),
          (sat_fIsPair hW (e := update (update e 0 (ZFSet.pair a.1 (f a).1)) 1 a.1) (by simpa using hpW)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp [f, e, hab])⟩
  exact heq ▸ hsW

private lemma sat_bounded_iff {W : Set ZFSet.{0}} (hW : InnerModel W) :
    ∀ φ, Bounded φ → ∀ e : ℕ → ZFSet.{0}, (∀ n, e n ∈ W) → (Sat W φ e ↔ Sat Set.univ φ e) := by
  intro φ
  induction φ with
  | mem i j => intro _ _ _; rfl
  | eq i j => intro _ _ _; rfl
  | neg φ ih => intro hb e he; exact not_congr (ih hb e he)
  | and φ ψ ihφ ihψ => intro hb e he; exact and_congr (ihφ hb.1 e he) (ihψ hb.2 e he)
  | all _ _ => intro hb; exact False.elim hb
  | ball i j φ ih =>
    intro hb e he
    simp only [Sat, Set.mem_univ, true_implies]
    constructor
    · intro h x hx
      have hxW : x ∈ W := hW.trans _ (he j) x hx
      exact (ih hb (update e i x) fun n => by
        by_cases hni : n = i
        · subst hni; simpa using hxW
        · simpa [update_of_ne hni] using he n).mp (h x hxW hx)
    · intro h x hxW hx
      exact (ih hb (update e i x) fun n => by
        by_cases hni : n = i
        · subst hni; simpa using hxW
        · simpa [update_of_ne hni] using he n).mpr (h x hx)

end MO439938

open MO439938 in
theorem OMA.solution : type_of% @OMA.S_mo_439938.main := by
  refine ⟨fun W hW => inner_to_cat hW, ?_⟩
  intro M
  have hfaith : (incl M).Faithful := ⟨fun h => Subtype.ext h⟩
  have hsub_to_full : (∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1) → (incl M).Full := by
    intro hsub
    refine ⟨fun {x y} f => ?_⟩
    -- Use graphSet f ⊆ prod_cov
    have hmem_graph : graphSet f ∈ M.1 := by
      obtain ⟨z, hzW, hz⟩ := M.2.cover (graphSet f) fun p hp => by
        obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hp
        exact zpair_mem M.2.toInnerModel (M.2.trans _ x.mem _ a.2) (M.2.trans _ y.mem _ (f a).2)
      exact hsub z hzW (graphSet f) hz
    exact ⟨⟨f, hmem_graph⟩, rfl⟩
  have hfull_to_sub : (incl M).Full → ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 := by
    classical
    intro hfull x hx y hyx
    have hemp : (∅ : ZFSet.{0}) ∈ M.1 := empty_mem M.2.toInnerModel hx
    have h1 : ({∅} : ZFSet.{0}) ∈ M.1 := sgl_mem M.2.toInnerModel hemp
    have htwo : ({∅, {∅}} : ZFSet.{0}) ∈ M.1 := pair_set_mem M.2.toInnerModel hemp h1
    let f : (incl M).obj ⟨x, hx⟩ ⟶ (incl M).obj ⟨{∅, {∅}}, htwo⟩ := fun a =>
      if a.1 ∈ y then ⟨{∅}, ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
      else ⟨∅, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
    haveI : (incl M).Full := hfull
    let g : (⟨x, hx⟩ : SetsOf M) ⟶ ⟨{∅, {∅}}, htwo⟩ :=
      (incl M).preimage (X := ⟨x, hx⟩) (Y := ⟨{∅, {∅}}, htwo⟩) f
    have hmap : g.1 = f := (incl M).map_preimage f
    have hsep := sep_subset_of_graph M.2.toInnerModel hx htwo g.1 g.2 h1
    have heq : ZFSet.sep (fun a => ∃ ha : a ∈ x, (g.1 ⟨a, ha⟩).1 = {∅}) x = y := by
      ext a; rw [ZFSet.mem_sep, hmap]; constructor
      · rintro ⟨_, ha, hfa⟩
        dsimp only [f] at hfa
        by_contra hny
        rw [if_neg hny] at hfa
        have hbad : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
        rw [← hfa] at hbad
        exact ZFSet.notMem_empty _ hbad
      · intro ha
        exact ⟨hyx ha, hyx ha, by simp [f, ha]⟩
    exact heq ▸ hsep
  have hsub_to_univ : (∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1) → M.1 = Set.univ := by
    intro hsub
    ext y; simp only [Set.mem_univ, iff_true]
    induction y using ZFSet.inductionOn with
    | h y ih =>
      obtain ⟨z, hzW, hz⟩ := M.2.cover y ih
      exact hsub z hzW y hz
  have huniv_to_sub : M.1 = Set.univ → ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 :=
    fun h _ _ y _ => h ▸ Set.mem_univ y
  have hleft_to_sub : (incl M).IsLeftAdjoint → ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 := by
    classical
    intro hL x hx y hyx
    have hemp : (∅ : ZFSet.{0}) ∈ M.1 := empty_mem M.2.toInnerModel hx
    have h1 : ({∅} : ZFSet.{0}) ∈ M.1 := sgl_mem M.2.toInnerModel hemp
    have htwo : ({∅, {∅}} : ZFSet.{0}) ∈ M.1 := pair_set_mem M.2.toInnerModel hemp h1
    let adj := Adjunction.ofIsLeftAdjoint (incl M)
    let pt : SetsOf M := ⟨{∅}, h1⟩
    let two : SetsV := ⟨{∅, {∅}}⟩
    let c0 : (incl M).obj pt ⟶ two := fun _ => ⟨∅, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
    let c1 : (incl M).obj pt ⟶ two := fun _ => ⟨{∅}, ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
    let k0 := adj.homEquiv pt two c0
    let k1 := adj.homEquiv pt two c1
    let e0 : {u // u ∈ ({∅} : ZFSet.{0})} := ⟨∅, ZFSet.mem_singleton.mpr rfl⟩
    have hne_t : (k1.1 e0).1 ≠ (k0.1 e0).1 := by
      intro heq
      have hk_eq : k1 = k0 := Subtype.ext (funext fun u => Subtype.ext (by
        have hu : u = e0 := Subtype.ext (ZFSet.mem_singleton.mp u.2)
        rw [hu, heq]))
      have hc_eq : c1 = c0 := (adj.homEquiv pt two).injective hk_eq
      have := congr_arg Subtype.val (congr_fun hc_eq e0)
      have hbad : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
      have hthis : ({∅} : ZFSet.{0}) = ∅ := this
      rw [hthis] at hbad
      exact ZFSet.notMem_empty _ hbad
    let χ : (incl M).obj ⟨x, hx⟩ ⟶ two := fun a =>
      if a.1 ∈ y then ⟨{∅}, ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
      else ⟨∅, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
    let g := adj.homEquiv ⟨x, hx⟩ two χ
    have ht1W : (k1.1 e0).1 ∈ M.1 := M.2.trans _ ((incl M).rightAdjoint.obj two).mem _ (k1.1 e0).2
    have hsep := sep_subset_of_graph M.2.toInnerModel hx ((incl M).rightAdjoint.obj two).mem g.1 g.2 ht1W
    have heq : ZFSet.sep (fun a => ∃ ha : a ∈ x, (g.1 ⟨a, ha⟩).1 = (k1.1 e0).1) x = y := by
      ext a; rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨_, ha, hga⟩
        by_contra hny
        let ιa : pt ⟶ ⟨x, hx⟩ := ⟨fun _ => ⟨a, ha⟩, graph_const_mem M.2.toInnerModel h1 ⟨a, ha⟩ (M.2.trans _ hx _ ha)⟩
        have hnat := adj.homEquiv_naturality_left ιa χ
        have hcomp : (incl M).map ιa ≫ χ = c0 := by
          funext u; apply Subtype.ext; change (χ ⟨a, ha⟩).1 = ∅; simp [χ, hny]
        rw [hcomp] at hnat
        have hval := congr_arg Subtype.val (congr_fun (congr_arg Subtype.val hnat) e0)
        exact hne_t (hga.symm.trans hval.symm)
      · intro hay
        have ha : a ∈ x := hyx hay
        refine ⟨ha, ha, ?_⟩
        let ιa : pt ⟶ ⟨x, hx⟩ := ⟨fun _ => ⟨a, ha⟩, graph_const_mem M.2.toInnerModel h1 ⟨a, ha⟩ (M.2.trans _ hx _ ha)⟩
        have hnat := adj.homEquiv_naturality_left ιa χ
        have hcomp : (incl M).map ιa ≫ χ = c1 := by
          funext u; apply Subtype.ext; change (χ ⟨a, ha⟩).1 = {∅}; simp [χ, hay]
        rw [hcomp] at hnat
        exact (congr_arg Subtype.val (congr_fun (congr_arg Subtype.val hnat) e0)).symm
    exact heq ▸ hsep
  have hright_to_sub : (incl M).IsRightAdjoint → ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 := by
    classical
    intro hR x hx y hyx
    have hemp : (∅ : ZFSet.{0}) ∈ M.1 := empty_mem M.2.toInnerModel hx
    have h1 : ({∅} : ZFSet.{0}) ∈ M.1 := sgl_mem M.2.toInnerModel hemp
    have htwo : ({∅, {∅}} : ZFSet.{0}) ∈ M.1 := pair_set_mem M.2.toInnerModel hemp h1
    let adj := Adjunction.ofIsRightAdjoint (incl M)
    let Y : SetsV := ⟨y⟩
    let LY := (incl M).leftAdjoint.obj Y
    let η : Y ⟶ (incl M).obj LY := adj.unit.app Y
    have hη_surj : Surjective η := by
      intro b
      by_contra hnb
      push Not at hnb
      let c0 : {u // u ∈ ({∅, {∅}} : ZFSet.{0})} := ⟨∅, by simp⟩
      let c1 : {u // u ∈ ({∅, {∅}} : ZFSet.{0})} := ⟨{∅}, by simp⟩
      obtain ⟨fbFun, hfb_eq, hfb_ne, hfb_mem⟩ :=
        exists_ne_indicator M.2.toInnerModel LY.mem b c0 c1 hemp h1
      let fb : LY ⟶ ⟨{∅, {∅}}, htwo⟩ := ⟨fbFun, hfb_mem⟩
      let const1 : LY ⟶ ⟨{∅, {∅}}, htwo⟩ :=
        ⟨fun _ => c1, graph_const_mem M.2.toInnerModel LY.mem c1 h1⟩
      have hcomp : η ≫ (incl M).map fb = η ≫ (incl M).map const1 := by
        funext a; apply Subtype.ext; change (fbFun (η a)).1 = c1.1; rw [hfb_ne (η a) (hnb a)]
      have h1_eq : adj.homEquiv Y ⟨{∅, {∅}}, htwo⟩ fb = adj.homEquiv Y ⟨{∅, {∅}}, htwo⟩ const1 := by
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
        exact hcomp
      have heq_f : fb = const1 := (adj.homEquiv Y ⟨{∅, {∅}}, htwo⟩).injective h1_eq
      have hval : (∅ : ZFSet.{0}) = {∅} := by
        have h1' : fbFun b = c1 := congr_fun (congr_arg Subtype.val heq_f) b
        exact congr_arg Subtype.val (hfb_eq.symm.trans h1')
      have hbad : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
      rw [← hval] at hbad
      exact ZFSet.notMem_empty _ hbad
    let ι : Y ⟶ (incl M).obj ⟨x, hx⟩ := fun a => ⟨a.1, hyx a.2⟩
    let g : LY ⟶ ⟨x, hx⟩ := (adj.homEquiv Y ⟨x, hx⟩).symm ι
    have hg_η : η ≫ (incl M).map g = ι := by
      have h := (adj.homEquiv Y ⟨x, hx⟩).apply_symm_apply ι
      rw [Adjunction.homEquiv_unit] at h
      exact h
    let e : ℕ → ZFSet.{0} := fun n => if n = 1 then LY.carrier else if n = 2 then graphSet g.1 else x
    have heW : ∀ n, e n ∈ M.1 := fun n => by dsimp only [e]; split_ifs <;> first | exact LY.mem | exact g.2 | exact hx
    obtain ⟨s, hsW, hs⟩ := M.2.sep (fExB 3 1 (fExB 4 2 (fIsPair 3 0 4 5 6))) e heW x hx
    have heq : s = y := by
      ext a; rw [hs a]; constructor
      · rintro ⟨_, hsat⟩
        simp only [sat_exB] at hsat
        obtain ⟨u, _, hu, p, hpW, hpg, hpair⟩ := hsat
        have hp' := (sat_fIsPair M.2.toInnerModel
          (e := update (update (update e 0 a) 3 u) 4 p) (by simpa using hpW)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp hpair
        have hp'' : p = ZFSet.pair u a := by simpa [e] using hp'
        have hpg' : ZFSet.pair u a ∈ graphSet g.1 := by
          have : p ∈ graphSet g.1 := by simpa [e] using hpg
          exact hp'' ▸ this
        obtain ⟨u', hu'⟩ := ZFSet.mem_range.mp hpg'
        obtain ⟨hueq, haeq⟩ := ZFSet.pair_injective hu'
        obtain ⟨v, hv⟩ := hη_surj u'
        have hgv := congr_arg Subtype.val (congr_fun hg_η v)
        change (g.1 (η v)).1 = v.1 at hgv
        rw [hv, haeq] at hgv
        exact hgv ▸ v.2
      · intro hay
        have ha : a ∈ x := hyx hay
        refine ⟨ha, ?_⟩
        simp only [sat_exB]
        let v : {u // u ∈ y} := ⟨a, hay⟩
        have hgv : (g.1 (η v)).1 = a := congr_arg Subtype.val (congr_fun hg_η v)
        have hpg : ZFSet.pair (η v).1 a ∈ graphSet g.1 := ZFSet.mem_range.mpr ⟨η v, by rw [hgv]⟩
        have hpW := M.2.trans _ g.2 _ hpg
        exact ⟨(η v).1, M.2.trans _ LY.mem _ (η v).2,
          by change (η v).1 ∈ LY.carrier; exact (η v).2,
          ZFSet.pair (η v).1 a, hpW, by simpa [e] using hpg,
          (sat_fIsPair M.2.toInnerModel
            (e := update (update (update e 0 a) 3 (η v).1) 4 (ZFSet.pair (η v).1 a))
            (by simpa using hpW) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by simp)⟩
    exact heq ▸ hsW
  have huniv_to_left : M.1 = Set.univ → (incl M).IsLeftAdjoint := by
    intro huniv
    have hmem : ∀ s : ZFSet.{0}, s ∈ M.1 := fun s => by rw [huniv]; trivial
    let inv : SetsV ⥤ SetsOf M :=
      { obj := fun x => ⟨x.carrier, hmem _⟩
        map := fun f => ⟨f, hmem _⟩ }
    let eqv : SetsOf M ≌ SetsV :=
      { functor := incl M
        inverse := inv
        unitIso := Iso.refl _
        counitIso := Iso.refl _ }
    exact eqv.toAdjunction.isLeftAdjoint
  have huniv_to_right : M.1 = Set.univ → (incl M).IsRightAdjoint := by
    intro huniv
    have hmem : ∀ s : ZFSet.{0}, s ∈ M.1 := fun s => by rw [huniv]; trivial
    let inv : SetsV ⥤ SetsOf M :=
      { obj := fun x => ⟨x.carrier, hmem _⟩
        map := fun f => ⟨f, hmem _⟩ }
    let eqv : SetsV ≌ SetsOf M :=
      { functor := inv
        inverse := incl M
        unitIso := Iso.refl _
        counitIso := Iso.refl _ }
    exact eqv.toAdjunction.isRightAdjoint
  have hTFAE : [(incl M).Full, (incl M).IsLeftAdjoint, (incl M).IsRightAdjoint,
      ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1, M.1 = Set.univ].TFAE := by
    tfae_have 1 → 4 := hfull_to_sub
    tfae_have 4 → 1 := hsub_to_full
    tfae_have 4 → 5 := hsub_to_univ
    tfae_have 5 → 4 := huniv_to_sub
    tfae_have 2 → 4 := hleft_to_sub
    tfae_have 5 → 2 := huniv_to_left
    tfae_have 3 → 4 := hright_to_sub
    tfae_have 5 → 3 := huniv_to_right
    tfae_finish
  refine ⟨hfaith, hTFAE, ?_, sat_bounded_iff M.2.toInnerModel⟩
  rintro ⟨x, y, f, hsurj, hno_sec⟩
  have hnot_full : ¬ (incl M).Full := by
    intro hfull
    haveI : (incl M).Full := hfull
    let s : {b // b ∈ y.carrier} → {a // a ∈ x.carrier} := fun b => Classical.choose (hsurj b)
    let g : y ⟶ x := (incl M).preimage s
    have hgs : g.1 = s := (incl M).map_preimage s
    obtain ⟨b, hb⟩ := hno_sec g
    rw [hgs] at hb
    exact hb (Classical.choose_spec (hsurj b))
  have hne_univ : M.1 ≠ Set.univ := fun h => hnot_full ((hTFAE.out 4 0).mp h)
  have hnot_L : ¬ (incl M).IsLeftAdjoint := fun h => hnot_full ((hTFAE.out 1 0).mp h)
  have hnot_R : ¬ (incl M).IsRightAdjoint := fun h => hnot_full ((hTFAE.out 2 0).mp h)
  have hnot_sub : ¬ ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 := fun h => hnot_full ((hTFAE.out 3 0).mp h)
  push Not at hnot_sub
  exact ⟨hne_univ, hnot_full, hnot_L, hnot_R, hnot_sub⟩
