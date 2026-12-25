import OMAStatements.S_mo_469633
import Mathlib

namespace OMA.S_mo_469633_Proof

open OMA.S_mo_469633

private def liftRen (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => r n + 1

private def ren (r : ℕ → ℕ) : Fm → Fm
  | .mem i j => .mem (r i) (r j)
  | .eq i j => .eq (r i) (r j)
  | .neg p => .neg (ren r p)
  | .and p q => .and (ren r p) (ren r q)
  | .all p => .all (ren (liftRen r) p)

private lemma sat_ren (M : Set ZFSet.{0}) (p : Fm) (r : ℕ → ℕ) (v : ℕ → ZFSet.{0}) :
    Sat M (ren r p) v ↔ Sat M p (v ∘ r) := by
  induction p generalizing r v with
  | mem i j => rfl
  | eq i j => rfl
  | neg p ih => exact not_congr (ih r v)
  | and p q ihp ihq => exact and_congr (ihp r v) (ihq r v)
  | all p ih =>
    refine forall₂_congr fun x _ => ?_
    rw [ih (liftRen r) (cons x v)]
    have hcomp : cons x v ∘ liftRen r = cons x (v ∘ r) := by
      funext n; cases n <;> rfl
    rw [hcomp]

private def fmOr (p q : Fm) : Fm := .neg (.and (.neg p) (.neg q))
private def fmImp (p q : Fm) : Fm := fmOr (.neg p) q
private def fmIff (p q : Fm) : Fm := .and (fmImp p q) (fmImp q p)
private def fmEx (p : Fm) : Fm := .neg (.all (.neg p))

private lemma sat_or (M : Set ZFSet.{0}) (p q : Fm) (v) :
    Sat M (fmOr p q) v ↔ Sat M p v ∨ Sat M q v := by
  simp only [fmOr, Sat]; tauto

private lemma sat_imp (M : Set ZFSet.{0}) (p q : Fm) (v) :
    Sat M (fmImp p q) v ↔ (Sat M p v → Sat M q v) := by
  simp only [fmImp, sat_or, Sat]; tauto

private lemma sat_iff (M : Set ZFSet.{0}) (p q : Fm) (v) :
    Sat M (fmIff p q) v ↔ (Sat M p v ↔ Sat M q v) := by
  simp only [fmIff, Sat, sat_imp]; tauto

private lemma sat_ex (M : Set ZFSet.{0}) (p : Fm) (v) :
    Sat M (fmEx p) v ↔ ∃ x ∈ M, Sat M p (cons x v) := by
  simp only [fmEx, Sat]; push Not; rfl

-- Helper: x is empty (var i)
private def fmIsEmpty (i : ℕ) : Fm := .all (.neg (.mem 0 (i + 1)))

private lemma sat_isEmpty {M : Set ZFSet.{0}} (hM : Dom M) (i : ℕ) (v : ℕ → ZFSet.{0})
    (hi : v i ∈ M) : Sat M (fmIsEmpty i) v ↔ v i = ∅ := by
  simp only [fmIsEmpty, Sat, cons]
  constructor
  · intro h
    ext y
    constructor
    · intro hy; exact (h y (hM.trans _ hi y hy) hy).elim
    · intro hy; exact (ZFSet.notMem_empty y hy).elim
  · intro h y _ hy; rw [h] at hy; exact ZFSet.notMem_empty y hy

-- Helper: z = {x, y}
private def fmIsPairSet (z x y : ℕ) : Fm :=
  .all (fmIff (.mem 0 (z + 1)) (fmOr (.eq 0 (x + 1)) (.eq 0 (y + 1))))

private lemma sat_isPairSet {M : Set ZFSet.{0}} (hM : Dom M) (z x y : ℕ) (v : ℕ → ZFSet.{0})
    (hz : v z ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    Sat M (fmIsPairSet z x y) v ↔ v z = ({v x, v y} : ZFSet.{0}) := by
  simp only [fmIsPairSet, Sat, sat_iff, sat_or, cons]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    constructor
    · intro hw; exact (h w (hM.trans _ hz w hw)).mp hw
    · rintro (rfl | rfl)
      · exact (h _ hx).mpr (Or.inl rfl)
      · exact (h _ hy).mpr (Or.inr rfl)
  · intro h w _
    rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton]

-- Helper: z = ZFSet.pair x y = {{x}, {x, y}}
private def fmIsOPair (z x y : ℕ) : Fm :=
  fmEx (fmEx (.and (fmIsPairSet 1 (x + 2) (x + 2))
    (.and (fmIsPairSet 0 (x + 2) (y + 2)) (fmIsPairSet (z + 2) 1 0))))

private lemma zfset_pair_eq (x y : ZFSet.{0}) :
    ZFSet.pair x y = ({{x, x}, {x, y}} : ZFSet.{0}) := by
  ext w
  simp [ZFSet.pair, eq_comm]

private lemma sat_isOPair {M : Set ZFSet.{0}} (hM : Dom M) (z x y : ℕ) (v : ℕ → ZFSet.{0})
    (hz : v z ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    Sat M (fmIsOPair z x y) v ↔ v z = ZFSet.pair (v x) (v y) := by
  simp only [fmIsOPair, sat_ex, Sat]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
    have ha' := (sat_isPairSet hM 1 (x + 2) (x + 2) (cons b (cons a v)) ha hx hx).mp h1
    have hb' := (sat_isPairSet hM 0 (x + 2) (y + 2) (cons b (cons a v)) hb hx hy).mp h2
    have hz' := (sat_isPairSet hM (z + 2) 1 0 (cons b (cons a v)) hz ha hb).mp h3
    change a = ({v x, v x} : ZFSet.{0}) at ha'
    change b = ({v x, v y} : ZFSet.{0}) at hb'
    change v z = ({a, b} : ZFSet.{0}) at hz'
    rw [hz', ha', hb', zfset_pair_eq]
  · intro h
    have ha : ({v x, v x} : ZFSet.{0}) ∈ M := hM.pair _ hx _ hx
    have hb : ({v x, v y} : ZFSet.{0}) ∈ M := hM.pair _ hx _ hy
    refine ⟨_, ha, _, hb, ?_, ?_, ?_⟩
    · exact (sat_isPairSet hM 1 (x + 2) (x + 2) (cons _ (cons _ v)) ha hx hx).mpr rfl
    · exact (sat_isPairSet hM 0 (x + 2) (y + 2) (cons _ (cons _ v)) hb hx hy).mpr rfl
    · exact (sat_isPairSet hM (z + 2) 1 0 (cons _ (cons _ v)) hz ha hb).mpr (by
        change v z = ({{v x, v x}, {v x, v y}} : ZFSet.{0})
        rw [h, zfset_pair_eq])

-- Helper: y = insert x x = {x} ∪ x (von Neumann successor)
private def fmIsSucc (y x : ℕ) : Fm :=
  .all (fmIff (.mem 0 (y + 1)) (fmOr (.mem 0 (x + 1)) (.eq 0 (x + 1))))

private lemma sat_isSucc {M : Set ZFSet.{0}} (hM : Dom M) (y x : ℕ) (v : ℕ → ZFSet.{0})
    (hy : v y ∈ M) (hx : v x ∈ M) :
    Sat M (fmIsSucc y x) v ↔ v y = insert (v x) (v x) := by
  simp only [fmIsSucc, Sat, sat_iff, sat_or, cons]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_insert_iff, or_comm]
    constructor
    · intro hw; exact (h w (hM.trans _ hy w hw)).mp hw
    · rintro (hw | rfl)
      · exact (h w (hM.trans _ hx w hw)).mpr (Or.inl hw)
      · exact (h _ hx).mpr (Or.inr rfl)
  · intro h w _
    rw [h, ZFSet.mem_insert_iff, or_comm]

-- Helper: w = omega (smallest inductive set: 0 ∈ w, closed under succ, every elem is 0 or succ of elem of w)
private def fmIsOmega (w : ℕ) : Fm :=
  .and (fmEx (.and (fmIsEmpty 0) (.mem 0 (w + 1))))
    (.and (.all (fmImp (.mem 0 (w + 1)) (fmEx (.and (fmIsSucc 0 1) (.mem 0 (w + 2))))))
      (.all (fmImp (.mem 0 (w + 1))
        (fmOr (fmIsEmpty 0) (fmEx (.and (.mem 0 (w + 2)) (fmIsSucc 1 0)))))))

private lemma mem_omega_iff (x : ZFSet.{0}) :
    x ∈ Ordinal.omega0.toZFSet ↔ ∃ n : ℕ, x = (n : Ordinal.{0}).toZFSet := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Ordinal.lt_omega0] at ha
    obtain ⟨n, rfl⟩ := ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

private lemma sat_isOmega {M : Set ZFSet.{0}} (hM : Dom M) (w : ℕ) (v : ℕ → ZFSet.{0})
    (hw : v w ∈ M) :
    Sat M (fmIsOmega w) v ↔ v w = Ordinal.omega0.toZFSet := by
  have hmem_succ : ∀ n : ℕ, ((n + 1 : ℕ) : Ordinal.{0}).toZFSet =
      insert ((n : Ordinal.{0}).toZFSet) ((n : Ordinal.{0}).toZFSet) := by
    intro n
    rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
  have h0_mem : (∅ : ZFSet.{0}) ∈ Ordinal.omega0.toZFSet := by
    rw [mem_omega_iff]
    exact ⟨0, by simp [Ordinal.toZFSet_zero]⟩
  constructor
  · rintro ⟨hex0, hsucc, hlim⟩
    obtain ⟨e, he, he0, hew⟩ := (sat_ex M _ _).mp hex0
    have he_eq : e = ∅ := (sat_isEmpty hM 0 (cons e v) he).mp he0
    subst he_eq
    change ∅ ∈ v w at hew
    have hsub : Ordinal.omega0.toZFSet ⊆ v w := by
      have hall : ∀ n : ℕ, (n : Ordinal.{0}).toZFSet ∈ v w := by
        intro n
        induction n with
        | zero => simpa [Ordinal.toZFSet_zero] using hew
        | succ n ih =>
          have hnm : (n : Ordinal.{0}).toZFSet ∈ M := hM.trans _ hw _ ih
          have h1 := (sat_imp M _ _ _).mp (hsucc _ hnm) ih
          obtain ⟨y, hy, hys, hyw⟩ := (sat_ex M _ _).mp h1
          have hyeq : y = insert (n : Ordinal.{0}).toZFSet (n : Ordinal.{0}).toZFSet :=
            (sat_isSucc hM 0 1 (cons y (cons _ v)) hy hnm).mp hys
          change y ∈ v w at hyw
          rw [hmem_succ, ← hyeq]; exact hyw
      intro x hx
      obtain ⟨n, rfl⟩ := (mem_omega_iff x).mp hx
      exact hall n
    have hsup : v w ⊆ Ordinal.omega0.toZFSet := by
      intro x
      refine (IsWellFounded.wf (r := (· ∈ · : ZFSet.{0} → ZFSet.{0} → Prop))).induction
        (C := fun x => x ∈ v w → x ∈ Ordinal.omega0.toZFSet) x fun x ih hxw => ?_
      rcases (sat_or M _ _ _).mp ((sat_imp M _ _ _).mp (hlim x (hM.trans _ hw _ hxw)) hxw) with h0 | hex
      · have hx0 : x = ∅ := (sat_isEmpty hM 0 (cons x v) (hM.trans _ hw _ hxw)).mp h0
        exact hx0 ▸ h0_mem
      · obtain ⟨y, hy, hyw, hxy⟩ := (sat_ex M _ _).mp hex
        have hx_eq : x = insert y y :=
          (sat_isSucc hM 1 0 (cons y (cons x v)) (hM.trans _ hw _ hxw) hy).mp hxy
        have hymem : y ∈ x := by rw [hx_eq]; exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
        have hyo : y ∈ Ordinal.omega0.toZFSet := ih y hymem hyw
        obtain ⟨n, rfl⟩ := (mem_omega_iff y).mp hyo
        rw [hx_eq, ← hmem_succ, mem_omega_iff]
        exact ⟨n + 1, rfl⟩
    ext x; exact ⟨fun hx => hsup hx, fun hx => hsub hx⟩
  · intro hw_eq
    refine ⟨?_, ?_, ?_⟩
    · refine (sat_ex M _ _).mpr ⟨∅, hM.trans _ hw _ (hw_eq ▸ h0_mem), ?_, by
        change (∅ : ZFSet.{0}) ∈ v w; rw [hw_eq]; exact h0_mem⟩
      exact (sat_isEmpty hM 0 (cons ∅ v) (hM.trans _ hw _ (hw_eq ▸ h0_mem))).mpr rfl
    · intro x hx
      rw [sat_imp]
      intro hxw
      have hxo : x ∈ Ordinal.omega0.toZFSet := hw_eq ▸ hxw
      obtain ⟨n, rfl⟩ := (mem_omega_iff x).mp hxo
      have hsy_mem : ((n + 1 : ℕ) : Ordinal.{0}).toZFSet ∈ v w := by
        rw [hw_eq, mem_omega_iff]; exact ⟨n + 1, rfl⟩
      have hsyM : ((n + 1 : ℕ) : Ordinal.{0}).toZFSet ∈ M := hM.trans _ hw _ hsy_mem
      refine (sat_ex M _ _).mpr ⟨((n + 1 : ℕ) : Ordinal.{0}).toZFSet, hsyM, ?_, hsy_mem⟩
      exact (sat_isSucc hM 0 1 (cons _ (cons _ v)) hsyM hx).mpr (hmem_succ n)
    · intro x hx
      rw [sat_imp]
      intro hxw
      have hxo : x ∈ Ordinal.omega0.toZFSet := hw_eq ▸ hxw
      obtain ⟨n, rfl⟩ := (mem_omega_iff x).mp hxo
      refine (sat_or M _ _ _).mpr ?_
      cases n with
      | zero =>
        left
        have h0eq : ((0 : ℕ) : Ordinal.{0}).toZFSet = ∅ := by simp [Ordinal.toZFSet_zero]
        rw [h0eq] at hx ⊢
        exact (sat_isEmpty hM 0 (cons ∅ v) hx).mpr rfl
      | succ n =>
        right
        have hnw : (n : Ordinal.{0}).toZFSet ∈ v w := by rw [hw_eq, mem_omega_iff]; exact ⟨n, rfl⟩
        have hnM : (n : Ordinal.{0}).toZFSet ∈ M := hM.trans _ hw _ hnw
        refine (sat_ex M _ _).mpr ⟨(n : Ordinal.{0}).toZFSet, hnM, hnw, ?_⟩
        exact (sat_isSucc hM 1 0 (cons _ (cons _ v)) hx hnM).mpr (hmem_succ n)

private lemma elem_mem {M : Set ZFSet.{0}} {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x ∈ y ↔ j x ∈ j y := by
  have := hj.2 (.mem 0 1) (cons x fun _ => y) (fun n => by cases n <;> simpa [cons])
  exact this

private lemma elem_eq {M : Set ZFSet.{0}} {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x = y ↔ j x = j y := by
  have := hj.2 (.eq 0 1) (cons x fun _ => y) (fun n => by cases n <;> simpa [cons])
  exact this

private lemma elem_empty {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j) :
    j ∅ = ∅ := by
  have h0M : (∅ : ZFSet.{0}) ∈ M := hM.trans _ hM.omega _ (by
    rw [mem_omega_iff]; exact ⟨0, by simp [Ordinal.toZFSet_zero]⟩)
  have h1 := (sat_isEmpty hM 0 (fun _ => ∅) h0M).mpr rfl
  have h2 := (hj.2 (fmIsEmpty 0) (fun _ => ∅) (fun _ => h0M)).mp h1
  exact (sat_isEmpty hM 0 (fun _ => j ∅) (hj.1 _ h0M)).mp h2

private lemma elem_succ {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    {x : ZFSet.{0}} (hx : x ∈ M) (hsx : insert x x ∈ M) :
    j (insert x x) = insert (j x) (j x) := by
  have h1 := (sat_isSucc hM 0 1 (cons (insert x x) fun _ => x) hsx hx).mpr rfl
  have h2 := (hj.2 (fmIsSucc 0 1) (cons (insert x x) fun _ => x)
    (fun n => by cases n <;> simpa [cons])).mp h1
  exact (sat_isSucc hM 0 1 (cons (j (insert x x)) fun _ => j x) (hj.1 _ hsx) (hj.1 _ hx)).mp h2

private lemma elem_nat {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    (n : ℕ) : j (n : Ordinal.{0}).toZFSet = (n : Ordinal.{0}).toZFSet := by
  induction n with
  | zero =>
    simpa [Ordinal.toZFSet_zero] using elem_empty hM hj
  | succ n ih =>
    have hnM : (n : Ordinal.{0}).toZFSet ∈ M := hM.trans _ hM.omega _ (by
      rw [mem_omega_iff]; exact ⟨n, rfl⟩)
    have hsn_eq : ((n + 1 : ℕ) : Ordinal.{0}).toZFSet =
        insert ((n : Ordinal.{0}).toZFSet) ((n : Ordinal.{0}).toZFSet) := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    have hsnM : insert ((n : Ordinal.{0}).toZFSet) ((n : Ordinal.{0}).toZFSet) ∈ M := by
      rw [← hsn_eq]
      exact hM.trans _ hM.omega _ (by rw [mem_omega_iff]; exact ⟨n + 1, rfl⟩)
    rw [hsn_eq, elem_succ hM hj hnM hsnM, ih]

private lemma elem_pair {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    j (ZFSet.pair x y) = ZFSet.pair (j x) (j y) := by
  have hpM : ZFSet.pair x y ∈ M := by
    rw [zfset_pair_eq]
    exact hM.pair _ (hM.pair _ hx _ hx) _ (hM.pair _ hx _ hy)
  have h1 := (sat_isOPair hM 0 1 2 (cons (ZFSet.pair x y) (cons x fun _ => y)) hpM hx hy).mpr rfl
  have h2 := (hj.2 (fmIsOPair 0 1 2) (cons (ZFSet.pair x y) (cons x fun _ => y))
    (fun n => by cases n with | zero => exact hpM | succ n => cases n <;> simpa [cons])).mp h1
  exact (sat_isOPair hM 0 1 2 (cons (j (ZFSet.pair x y)) (cons (j x) fun _ => j y))
    (hj.1 _ hpM) (hj.1 _ hx) (hj.1 _ hy)).mp h2

private lemma elem_defines {M : Set ZFSet.{0}} {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    {p : Fm} {s x : ZFSet.{0}} (hs : s ∈ M) (h : Defines M p s x) :
    Defines M p (j s) (j x) := by
  refine ⟨hj.1 _ h.1, ?_⟩
  let r : ℕ → ℕ | 0 => 0 | _ + 1 => 1
  let q : Fm := .all (fmIff (ren r p) (.eq 0 2))
  let v : ℕ → ZFSet.{0} | 0 => s | _ + 1 => x
  have hv : ∀ n, v n ∈ M := fun n => by
    cases n with
    | zero => exact hs
    | succ _ => exact h.1
  have hsat : Sat M q v := by
    intro y hy
    rw [sat_iff, sat_ren]
    have hc : cons y v ∘ r = cons y fun _ => s := by
      funext n; cases n <;> rfl
    rw [hc]
    exact h.2 y hy
  have hsat' := (hj.2 q v hv).mp hsat
  intro y hy
  have hy' := hsat' y hy
  rw [sat_iff, sat_ren] at hy'
  have hc : cons y (fun n => j (v n)) ∘ r = cons y fun _ => j s := by
    funext n; cases n <;> rfl
  rw [hc] at hy'
  exact hy'

private lemma elem_omega {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j) :
    j Ordinal.omega0.toZFSet = Ordinal.omega0.toZFSet := by
  have h1 := (sat_isOmega hM 0 (fun _ => Ordinal.omega0.toZFSet) hM.omega).mpr rfl
  have h2 := (hj.2 (fmIsOmega 0) (fun _ => Ordinal.omega0.toZFSet) (fun _ => hM.omega)).mp h1
  exact (sat_isOmega hM 0 (fun _ => j Ordinal.omega0.toZFSet) (hj.1 _ hM.omega)).mp h2

private lemma elem_seq_mem {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    {s : ZFSet.{0}} (hs : s ∈ M) (hseq : Seq {a | IsOrd a} s) :
    ∀ z, z ∈ j s ↔ ∃ n a, ZFSet.pair n a ∈ s ∧ z = ZFSet.pair n (j a) := by
  have hpair_mem_M : ∀ {n a}, ZFSet.pair n a ∈ s → n ∈ M ∧ a ∈ M := by
    intro n a hna
    have hpM : ZFSet.pair n a ∈ M := hM.trans _ hs _ hna
    have hs1 : ({n, a} : ZFSet.{0}) ∈ ZFSet.pair n a := by
      rw [zfset_pair_eq]; simp
    have hnaM : ({n, a} : ZFSet.{0}) ∈ M := hM.trans _ hpM _ hs1
    exact ⟨hM.trans _ hnaM _ (by simp), hM.trans _ hnaM _ (by simp)⟩
  let qDom : Fm := .all (fmImp (.mem 0 1) (fmEx (.and (.mem 0 3) (fmEx (fmIsOPair 2 1 0)))))
  have hqDom : Sat M qDom (cons s fun _ => Ordinal.omega0.toZFSet) := by
    intro z hz
    rw [sat_imp]
    intro hzs
    obtain ⟨n, hn, a, _, rfl⟩ := hseq.1 z hzs
    have ⟨hnM, haM⟩ := hpair_mem_M hzs
    refine (sat_ex M _ _).mpr ⟨n, hnM, hn, (sat_ex M _ _).mpr ⟨a, haM, ?_⟩⟩
    exact (sat_isOPair hM 2 1 0 (cons a (cons n (cons _ (cons s fun _ => Ordinal.omega0.toZFSet))))
      hz hnM haM).mpr rfl
  have hqDom' := (hj.2 qDom (cons s fun _ => Ordinal.omega0.toZFSet)
    (fun k => by cases k with | zero => exact hs | succ _ => exact hM.omega)).mp hqDom
  let qUniq : Fm := .all (fmImp (.mem 0 1)
    (.all (.all (.all (.all (fmImp (.and (fmIsOPair 3 4 1) (.and (.mem 3 6)
      (.and (fmIsOPair 2 4 0) (.mem 2 6)))) (.eq 1 0)))))))
  have hqUniq : Sat M qUniq (cons Ordinal.omega0.toZFSet fun _ => s) := by
    intro n hn
    rw [sat_imp]
    intro hnw
    change n ∈ Ordinal.omega0.toZFSet at hnw
    intro z1 hz1 z2 hz2 a1 ha1 a2 ha2
    rw [sat_imp]
    rintro ⟨hp1, h1s, hp2, h2s⟩
    let env := cons a2 (cons a1 (cons z2 (cons z1 (cons n (cons Ordinal.omega0.toZFSet fun _ => s)))))
    have he1 : z1 = ZFSet.pair n a1 := (sat_isOPair hM 3 4 1 env hz1 hn ha1).mp hp1
    have he2 : z2 = ZFSet.pair n a2 := (sat_isOPair hM 2 4 0 env hz2 hn ha2).mp hp2
    change z1 ∈ s at h1s
    change z2 ∈ s at h2s
    rw [he1] at h1s
    rw [he2] at h2s
    exact (hseq.2 n hnw).unique h1s h2s
  have hqUniq' := (hj.2 qUniq (cons Ordinal.omega0.toZFSet fun _ => s)
    (fun k => by cases k with | zero => exact hM.omega | succ _ => exact hs)).mp hqUniq
  have hjo : j Ordinal.omega0.toZFSet = Ordinal.omega0.toZFSet := elem_omega hM hj
  intro z
  constructor
  · intro hzs
    have hzM : z ∈ M := hM.trans _ (hj.1 _ hs) _ hzs
    have h1 := (sat_imp M _ _ _).mp (hqDom' z hzM) hzs
    obtain ⟨n, hnM, hnw, h2⟩ := (sat_ex M _ _).mp h1
    change n ∈ j Ordinal.omega0.toZFSet at hnw
    rw [hjo] at hnw
    obtain ⟨a', ha'M, hp'⟩ := (sat_ex M _ _).mp h2
    have hz_eq : z = ZFSet.pair n a' :=
      (sat_isOPair hM 2 1 0 (cons a' (cons n (cons z (cons (j s) fun _ => j Ordinal.omega0.toZFSet))))
        hzM hnM ha'M).mp hp'
    obtain ⟨k, rfl⟩ := (mem_omega_iff n).mp hnw
    obtain ⟨a, ha_mem, _⟩ := hseq.2 _ hnw
    have ⟨hkM, haM⟩ := hpair_mem_M ha_mem
    have hja_mem : ZFSet.pair (k : Ordinal.{0}).toZFSet (j a) ∈ j s := by
      have h := (elem_mem hj (hM.trans _ hs _ ha_mem) hs).mp ha_mem
      rwa [elem_pair hM hj hkM haM, elem_nat hM hj k] at h
    have hp_a' := (sat_isOPair hM 3 4 1
      (cons (j a) (cons a' (cons (ZFSet.pair (k : Ordinal.{0}).toZFSet (j a))
        (cons z (cons (k : Ordinal.{0}).toZFSet (cons (j Ordinal.omega0.toZFSet) fun _ => j s))))))
      hzM hkM ha'M).mpr hz_eq
    have hp_ja := (sat_isOPair hM 2 4 0
      (cons (j a) (cons a' (cons (ZFSet.pair (k : Ordinal.{0}).toZFSet (j a))
        (cons z (cons (k : Ordinal.{0}).toZFSet (cons (j Ordinal.omega0.toZFSet) fun _ => j s))))))
      (hM.trans _ (hj.1 _ hs) _ hja_mem) hkM (hj.1 _ haM)).mpr rfl
    have hmem_k : Sat M (.mem 0 1) (cons (k : Ordinal.{0}).toZFSet
        (fun n => j (cons Ordinal.omega0.toZFSet (fun _ => s) n))) := by
      change (k : Ordinal.{0}).toZFSet ∈ j Ordinal.omega0.toZFSet
      rwa [hjo]
    have hstep := (sat_imp M _ _ _).mp (hqUniq' _ hkM) hmem_k
      z hzM _ (hM.trans _ (hj.1 _ hs) _ hja_mem) a' ha'M (j a) (hj.1 _ haM)
    have hzs_sat : Sat M (.mem 3 6)
        (cons (j a) (cons a' (cons (ZFSet.pair (k : Ordinal.{0}).toZFSet (j a))
          (cons z (cons (k : Ordinal.{0}).toZFSet
            (fun n => j (cons Ordinal.omega0.toZFSet (fun _ => s) n))))))) := hzs
    have hja_sat : Sat M (.mem 2 6)
        (cons (j a) (cons a' (cons (ZFSet.pair (k : Ordinal.{0}).toZFSet (j a))
          (cons z (cons (k : Ordinal.{0}).toZFSet
            (fun n => j (cons Ordinal.omega0.toZFSet (fun _ => s) n))))))) := hja_mem
    have heq : a' = j a := (sat_imp M _ _ _).mp hstep ⟨hp_a', hzs_sat, hp_ja, hja_sat⟩
    exact ⟨_, a, ha_mem, by rw [hz_eq, heq]⟩
  · rintro ⟨n, a, hna, rfl⟩
    obtain ⟨n', hn'w, a', _, hpair_eq⟩ := hseq.1 _ hna
    obtain ⟨hn_eq, ha_eq⟩ := ZFSet.pair_inj.mp hpair_eq
    subst hn_eq ha_eq
    obtain ⟨k, rfl⟩ := (mem_omega_iff n).mp hn'w
    have ⟨hkM, haM⟩ := hpair_mem_M hna
    have h := (elem_mem hj (hM.trans _ hs _ hna) hs).mp hna
    rwa [elem_pair hM hj hkM haM, elem_nat hM hj k] at h

end OMA.S_mo_469633_Proof

open OMA.S_mo_469633 OMA.S_mo_469633_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_469633.main := by
  intro M hM hV
  have h1 : ∀ j k, Elem M j → Elem M k → (∀ a ∈ M, IsOrd a → j a = k a) → ∀ x ∈ M, j x = k x := by
    intro j k hj hk hord x hx
    obtain ⟨s, hs, hseq, p, hdef⟩ := hV x hx
    have hjs : j s = k s := by
      ext z
      rw [elem_seq_mem hM hj hs hseq, elem_seq_mem hM hk hs hseq]
      refine exists₂_congr fun n a => and_congr_right fun hna => ?_
      obtain ⟨n', _, a', ha'o, hp_eq⟩ := hseq.1 _ hna
      have ha_eq : a = a' := (ZFSet.pair_inj.mp hp_eq).2
      have hpM : ZFSet.pair n a ∈ M := hM.trans _ hs _ hna
      have hs1 : ({n, a} : ZFSet.{0}) ∈ ZFSet.pair n a := by
        rw [zfset_pair_eq]; simp
      have haM : a ∈ M := hM.trans _ (hM.trans _ hpM _ hs1) _ (by simp)
      rw [hord a haM (ha_eq ▸ ha'o)]
    have hdj := elem_defines hj hs hdef
    have hdk := elem_defines hk hs hdef
    rw [hjs] at hdj
    exact (hdk.2 (j x) hdj.1).mp ((hdj.2 (j x) hdj.1).mpr rfl)
  refine ⟨h1, ?_, ?_⟩
  · intro j hj s hs hseq
    exact ⟨elem_seq_mem hM hj hs hseq, fun p x hdef => elem_defines hj hs hdef⟩
  · intro j hj
    have hfix : ∀ s ∈ M, Seq {a | IsOrd a ∧ j a = a} s → ∀ x, Dfn M s x → j x = x := by
      intro s hs hseq x ⟨p, hdef⟩
      have hseqO : Seq {a | IsOrd a} s :=
        ⟨fun z hz => let ⟨n, hn, a, ha, eq⟩ := hseq.1 z hz; ⟨n, hn, a, ha.1, eq⟩, hseq.2⟩
      have hjs : j s = s := by
        ext z
        rw [elem_seq_mem hM hj hs hseqO]
        constructor
        · rintro ⟨n, a, hna, rfl⟩
          obtain ⟨_, _, a', ha', hp_eq⟩ := hseq.1 _ hna
          have ha_eq : a = a' := (ZFSet.pair_inj.mp hp_eq).2
          rwa [ha_eq, ha'.2, ← ha_eq]
        · intro hzs
          obtain ⟨n, _, a, ha, rfl⟩ := hseq.1 z hzs
          exact ⟨n, a, hzs, by rw [ha.2]⟩
      have hdj := elem_defines hj hs hdef
      rw [hjs] at hdj
      exact (hdef.2 (j x) hdj.1).mp ((hdj.2 (j x) hdj.1).mpr rfl)
    refine ⟨hfix, ?_⟩
    rintro ⟨x, hxM, hne⟩
    refine ⟨⟨x, hxM, fun ⟨s, hs, hseq, hdfn⟩ => hne (hfix s hs hseq x hdfn)⟩, ?_⟩
    by_contra hall
    push Not at hall
    have hid : Elem M id := ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩
    exact hne (h1 j id hj hid (fun a ha hao => hall a ha hao) x hxM)
