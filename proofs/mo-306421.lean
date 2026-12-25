import OMAStatements.S_mo_306421
import Mathlib

namespace OMA.S_mo_306421.Proof

open FirstOrder

/-! ### 1. Existence of the Rado graph on ℕ -/

private def radoGraph : SimpleGraph ℕ where
  Adj x y := if x < y then y.testBit x = true else if y < x then x.testBit y = true else False
  symm := ⟨by
    intro x y h
    by_cases h1 : x < y
    · have h2 : ¬ y < x := not_lt.2 h1.le
      simp only [h1, ite_true] at h
      simp only [h2, h1, ite_false, ite_true, h]
    · by_cases h2 : y < x
      · simp only [h1, h2, ite_false, ite_true] at h ⊢
        exact h
      · simp [h1, h2] at h⟩
  loopless := ⟨fun x h => by simp at h⟩

private lemma testBit_pow_add_lt {M s u : ℕ} (hu : u < M) :
    (2 ^ M + s).testBit u = s.testBit u := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdvd : 2 ^ (u + 1) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hu
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  have h1 : (2 ^ (u + 1) * q + s) / 2 ^ u = 2 * q + s / 2 ^ u := by
    rw [show 2 ^ (u + 1) * q = 2 ^ u * (2 * q) by rw [pow_succ]; ring, add_comm,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), add_comm]
  rw [h1]
  have hmod : (1 &&& (2 * q + s / 2 ^ u)) = (1 &&& (s / 2 ^ u)) := by
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
    omega
  rw [hmod]

private lemma sum_two_pow_lt {S : Finset ℕ} {M : ℕ} (hS : ∀ a ∈ S, a < M) :
    ∑ a ∈ S, 2 ^ a < 2 ^ M := by
  have hsub : S ⊆ Finset.range M := fun a ha => Finset.mem_range.2 (hS a ha)
  have hgeom : ∀ k : ℕ, ∑ a ∈ Finset.range k, 2 ^ a = 2 ^ k - 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
  calc ∑ a ∈ S, 2 ^ a
      ≤ ∑ a ∈ Finset.range M, 2 ^ a := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ M - 1 := hgeom M
    _ < 2 ^ M := Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)

private lemma testBit_sum_two_pow : ∀ (n : ℕ) (S : Finset ℕ), S.card = n → ∀ u : ℕ,
    (∑ a ∈ S, 2 ^ a).testBit u = decide (u ∈ S) := by
  intro n
  induction n with
  | zero =>
    intro S hS u
    have h0 : S = ∅ := Finset.card_eq_zero.1 hS
    simp [h0]
  | succ n ih =>
    intro S hS u
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    let M : ℕ := S.max' hne
    have hM : M ∈ S := Finset.max'_mem S hne
    have hT_lt : ∀ a ∈ S.erase M, a < M := fun a ha =>
      lt_of_le_of_ne (Finset.le_max' S a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
    have hcardT : (S.erase M).card = n := by rw [Finset.card_erase_of_mem hM, hS]; omega
    have hsum_eq : ∑ a ∈ S, 2 ^ a = 2 ^ M + ∑ a ∈ S.erase M, 2 ^ a :=
      (Finset.add_sum_erase S (fun a => 2 ^ a) hM).symm
    have hlt_pow : ∑ a ∈ S.erase M, 2 ^ a < 2 ^ M := sum_two_pow_lt hT_lt
    rw [hsum_eq]
    rcases lt_trichotomy u M with hlt | rfl | hgt
    · rw [testBit_pow_add_lt hlt, ih (S.erase M) hcardT u]
      have : u ∈ S.erase M ↔ u ∈ S := by simp [ne_of_lt hlt]
      simp [this]
    · simp only [hM, decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [add_comm, Nat.add_div_right _ (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hlt_pow]
      decide
    · have hnot : u ∉ S := fun hu => not_lt.2 (Finset.le_max' S u hu) hgt
      simp only [hnot, decide_false]
      apply Nat.testBit_lt_two_pow
      calc 2 ^ M + ∑ a ∈ S.erase M, 2 ^ a
          < 2 ^ M + 2 ^ M := Nat.add_lt_add_left hlt_pow _
        _ = 2 ^ (M + 1) := by ring
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hgt

private lemma isRandom_radoGraph : IsRandom radoGraph := by
  intro A B hdisj
  let M : ℕ := (A ∪ B).sup id + 1
  let z : ℕ := 2 ^ M + ∑ a ∈ A, 2 ^ a
  have hlt_M : ∀ u ∈ A ∪ B, u < M := fun u hu =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hu)
  have hlt_z : ∀ u ∈ A ∪ B, u < z := fun u hu => by
    have h1 : u < M := hlt_M u hu
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    omega
  have hz_test : ∀ u ∈ A ∪ B, z.testBit u = true ↔ u ∈ A := by
    intro u hu
    have huM : u < M := hlt_M u hu
    rw [show z = 2 ^ M + ∑ a ∈ A, 2 ^ a from rfl, testBit_pow_add_lt huM,
        testBit_sum_two_pow A.card A rfl u]
    simp
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro hz; exact (lt_irrefl z) (hlt_z z (Finset.mem_union_left B hz))
  · intro hz; exact (lt_irrefl z) (hlt_z z (Finset.mem_union_right A hz))
  · intro a ha
    have hu : a ∈ A ∪ B := Finset.mem_union_left B ha
    have hlt := hlt_z a hu
    change (if a < z then z.testBit a = true else if z < a then a.testBit z = true else False)
    rw [if_pos hlt]
    exact (hz_test a hu).2 ha
  · intro b hb
    have hu : b ∈ A ∪ B := Finset.mem_union_right A hb
    have hlt := hlt_z b hu
    change ¬ (if b < z then z.testBit b = true else if z < b then b.testBit z = true else False)
    rw [if_pos hlt]
    have hnb : b ∉ A := Finset.disjoint_right.1 hdisj hb
    intro ht; exact hnb ((hz_test b hu).1 ht)

/-! ### 2. Independence property (not stable) -/

private lemma exists_infinite_seq {V : Type} (G : SimpleGraph V) (hG : IsRandom G) :
    ∃ f : ℕ → V, Function.Injective f := by
  classical
  let build : (n : ℕ) → { g : Fin n → V // Function.Injective g } :=
    Nat.rec ⟨Fin.elim0, fun i => i.elim0⟩ fun n ih =>
      let S : Finset V := Finset.univ.image ih.1
      let hex := hG ∅ S (Finset.disjoint_empty_left _)
      let z : V := hex.choose
      have hz : z ∉ S := hex.choose_spec.2.1
      ⟨Fin.snoc (α := fun _ => V) ih.1 z, by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hz (Finset.mem_image.2 ⟨j', Finset.mem_univ _, hij.symm⟩))
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hz (Finset.mem_image.2 ⟨i', Finset.mem_univ _, hij⟩))
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (ih.2 hij)⟩
  refine ⟨fun n => (build (n + 1)).1 (Fin.last n), ?_⟩
  have hcompat : ∀ n m : ℕ, (h : n ≤ m) → ∀ i : Fin n,
      (build m).1 (Fin.castLE h i) = (build n).1 i := by
    intro n m h
    induction h with
    | refl => intro i; rfl
    | @step k hk ih =>
      intro i
      have hcast : Fin.castLE (Nat.le_succ_of_le hk) i = (Fin.castLE hk i).castSucc := Fin.ext rfl
      rw [hcast]
      exact (Fin.snoc_castSucc (α := fun _ => V) _ (build k).1 (Fin.castLE hk i)).trans (ih i)
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 := hcompat (a + 1) (b + 1) (Nat.succ_le_succ hlt.le) (Fin.last a)
    have := (build (b + 1)).2 (h1.trans hab)
    simp [Fin.ext_iff] at this
    omega
  · rfl
  · have h1 := hcompat (b + 1) (a + 1) (Nat.succ_le_succ hgt.le) (Fin.last b)
    have := (build (a + 1)).2 (h1.trans hab.symm)
    simp [Fin.ext_iff] at this
    omega

private lemma has_independenceProperty {V : Type} (G : SimpleGraph V) (hG : IsRandom G) :
    ∃ φ : Language.graph.Formula (Fin 1 ⊕ Fin 1), IndependenceProperty (Holds G φ) := by
  classical
  let φ : Language.graph.Formula (Fin 1 ⊕ Fin 1) :=
    Language.Relations.boundedFormula₂ Language.adj
      (Language.Term.var (Sum.inl (Sum.inl 0))) (Language.Term.var (Sum.inl (Sum.inr 0)))
  obtain ⟨f, hf⟩ := exists_infinite_seq G hG
  refine ⟨φ, fun j _ => f j, fun F S => ?_⟩
  let A : Finset V := (F ∩ S).image f
  let B : Finset V := (F \ S).image f
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hvA
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hvB
    have : j = i := hf hij
    subst this
    simp at hi hj
    exact hj.2 hi.2
  obtain ⟨z, _, _, hA, hB⟩ := hG A B hdisj
  refine ⟨fun _ => z, fun j hj => ?_⟩
  have hreal : Holds G φ (fun _ => z) (fun _ => f j) ↔ G.Adj z (f j) := by
    let := G.structure
    change G.Adj (Language.Term.realize (Sum.elim (Sum.elim (fun _ => z) (fun _ => f j)) Fin.elim0)
        (Language.Term.var (Sum.inl (Sum.inl 0))))
      (Language.Term.realize (Sum.elim (Sum.elim (fun _ => z) (fun _ => f j)) Fin.elim0)
        (Language.Term.var (Sum.inl (Sum.inr 0)))) ↔ G.Adj z (f j)
    rfl
  rw [hreal]
  constructor
  · intro hadj
    by_contra hnot
    exact hB (f j) (Finset.mem_image.2 ⟨j, Finset.mem_sdiff.2 ⟨hj, hnot⟩, rfl⟩)
      ((G.adj_comm _ _).1 hadj)
  · intro hjS
    exact (G.adj_comm _ _).1 (hA (f j) (Finset.mem_image.2 ⟨j, Finset.mem_inter.2 ⟨hj, hjS⟩, rfl⟩))

/-! ### 3. Quantifier elimination and simplicity (no tree property) -/

private def SameType {V : Type} (G : SimpleGraph V) {α : Type} (f g : α → V) : Prop :=
  (∀ x y : α, f x = f y ↔ g x = g y) ∧ (∀ x y : α, G.Adj (f x) (f y) ↔ G.Adj (g x) (g y))

private lemma extend_sameType {V : Type} (G : SimpleGraph V) (hG : IsRandom G)
    {α : Type} [Finite α] {f g : α → V} (hst : SameType G f g) (x : V) :
    ∃ y : V, SameType G (Sum.elim f (fun _ : Unit => x)) (Sum.elim g (fun _ : Unit => y)) := by
  classical
  cases nonempty_fintype α
  by_cases hex : ∃ a : α, x = f a
  · obtain ⟨a, rfl⟩ := hex
    refine ⟨g a, ?_, ?_⟩
    · intro p q
      cases p <;> cases q
      · exact hst.1 _ _
      · exact hst.1 _ a
      · exact hst.1 a _
      · simp
    · intro p q
      cases p <;> cases q
      · exact hst.2 _ _
      · exact hst.2 _ a
      · exact hst.2 a _
      · simp
  · push Not at hex
    let A : Finset V := (Finset.univ.filter fun a : α => G.Adj (f a) x).image g
    let B : Finset V := (Finset.univ.filter fun a : α => ¬ G.Adj (f a) x).image g
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hvA
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hvB
      have hfeq : f b = f a := (hst.1 b a).2 hab
      simp at ha hb
      exact hb (hfeq ▸ ha)
    obtain ⟨y, hyA, hyB, hAy, hBy⟩ := hG A B hdisj
    have hne : ∀ a : α, g a ≠ y := fun a h => by
      by_cases hadj : G.Adj (f a) x
      · exact hyA (h ▸ Finset.mem_image.2 ⟨a, by simp [hadj], rfl⟩)
      · exact hyB (h ▸ Finset.mem_image.2 ⟨a, by simp [hadj], rfl⟩)
    have hadj_iff : ∀ a : α, G.Adj (f a) x ↔ G.Adj (g a) y := fun a => by
      constructor
      · intro h; exact hAy (g a) (Finset.mem_image.2 ⟨a, by simp [h], rfl⟩)
      · intro h
        by_contra hn
        exact hBy (g a) (Finset.mem_image.2 ⟨a, by simp [hn], rfl⟩) h
    refine ⟨y, ?_, ?_⟩
    · intro p q
      cases p <;> cases q
      · exact hst.1 _ _
      · exact ⟨fun h => False.elim (hex _ h.symm), fun h => False.elim (hne _ h)⟩
      · exact ⟨fun h => False.elim (hex _ h), fun h => False.elim (hne _ h.symm)⟩
      · simp
    · intro p q
      cases p <;> cases q
      · exact hst.2 _ _
      · exact hadj_iff _
      · exact (G.adj_comm _ _).trans ((hadj_iff _).trans (G.adj_comm _ _))
      · simp

private lemma term_eq_var {α : Type} {l : ℕ} (t : Language.graph.Term (α ⊕ Fin l)) :
    ∃ x : α ⊕ Fin l, t = Language.Term.var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | func f _ => exact f.elim

private lemma realize_iff_of_sameType {V : Type} (G : SimpleGraph V) (hG : IsRandom G) :
    ∀ {α : Type} [Finite α] {l : ℕ} (φ : Language.graph.BoundedFormula α l)
      {v₁ v₂ : α → V} {xs₁ xs₂ : Fin l → V},
      SameType G (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂) →
      (@Language.BoundedFormula.Realize Language.graph V G.structure α l φ v₁ xs₁ ↔
        @Language.BoundedFormula.Realize Language.graph V G.structure α l φ v₂ xs₂) := by
  let := G.structure
  intro α _ l φ
  induction φ with
  | falsum => intros; rfl
  | equal t₁ t₂ =>
    intro v₁ v₂ xs₁ xs₂ hst
    obtain ⟨x₁, rfl⟩ := term_eq_var t₁
    obtain ⟨x₂, rfl⟩ := term_eq_var t₂
    simpa [Language.BoundedFormula.Realize] using hst.1 x₁ x₂
  | rel R ts =>
    intro v₁ v₂ xs₁ xs₂ hst
    cases R
    obtain ⟨x₀, hx₀⟩ := term_eq_var (ts 0)
    obtain ⟨x₁, hx₁⟩ := term_eq_var (ts 1)
    change G.Adj (Language.Term.realize (Sum.elim v₁ xs₁) (ts 0))
        (Language.Term.realize (Sum.elim v₁ xs₁) (ts 1)) ↔
      G.Adj (Language.Term.realize (Sum.elim v₂ xs₂) (ts 0))
        (Language.Term.realize (Sum.elim v₂ xs₂) (ts 1))
    rw [hx₀, hx₁]
    exact hst.2 x₀ x₁
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v₁ v₂ xs₁ xs₂ hst
    simp only [Language.BoundedFormula.Realize]
    exact imp_congr (ih₁ hst) (ih₂ hst)
  | all ψ ih =>
    intro v₁ v₂ xs₁ xs₂ hst
    simp only [Language.BoundedFormula.Realize]
    have map_snoc : ∀ {l' : ℕ} (v : α → V) (xs : Fin l' → V) (z : V) (p : α ⊕ Fin (l' + 1)),
        Sum.elim v (Fin.snoc (α := fun _ => V) xs z) p =
        Sum.elim (Sum.elim v xs) (fun _ : Unit => z)
          (match p with
           | Sum.inl a => Sum.inl (Sum.inl a)
           | Sum.inr i => Fin.lastCases (Sum.inr ()) (fun j => Sum.inl (Sum.inr j)) i) := by
      intro l' v xs z p
      cases p with
      | inl a => rfl
      | inr i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
    constructor
    · intro h y
      have hst' : SameType G (Sum.elim v₂ xs₂) (Sum.elim v₁ xs₁) :=
        ⟨fun p q => (hst.1 p q).symm, fun p q => (hst.2 p q).symm⟩
      obtain ⟨x, hxy⟩ := extend_sameType G hG hst' y
      have hxy' : SameType G (Sum.elim v₁ (Fin.snoc xs₁ x)) (Sum.elim v₂ (Fin.snoc xs₂ y)) := by
        refine ⟨fun p q => ?_, fun p q => ?_⟩
        · rw [map_snoc, map_snoc, map_snoc, map_snoc]; exact (hxy.1 _ _).symm
        · rw [map_snoc, map_snoc, map_snoc, map_snoc]; exact (hxy.2 _ _).symm
      exact (ih hxy').1 (h x)
    · intro h x
      obtain ⟨y, hxy⟩ := extend_sameType G hG hst x
      have hxy' : SameType G (Sum.elim v₁ (Fin.snoc xs₁ x)) (Sum.elim v₂ (Fin.snoc xs₂ y)) := by
        refine ⟨fun p q => ?_, fun p q => ?_⟩
        · rw [map_snoc, map_snoc, map_snoc, map_snoc]; exact hxy.1 _ _
        · rw [map_snoc, map_snoc, map_snoc, map_snoc]; exact hxy.2 _ _
      exact (ih hxy').2 (h y)

/-! ### 4. Δ-system lemma -/

private lemma delta_system {V : Type} [DecidableEq V] :
    ∀ (m : ℕ) (I : Set ℕ) (S : ℕ → Finset V),
      I.Infinite → (∀ j ∈ I, (S j).card ≤ m) →
      ∃ (J : Set ℕ) (R : Finset V), J ⊆ I ∧ J.Infinite ∧
        ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → S j₁ ∩ S j₂ = R := by
  intro m
  induction m with
  | zero =>
    intro I S hI hcard
    refine ⟨I, ∅, Set.Subset.rfl, hI, fun j₁ hj₁ j₂ _ _ => ?_⟩
    have h0 : S j₁ = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hcard j₁ hj₁))
    simp [h0]
  | succ m ih =>
    intro I S hI hcard
    by_cases hfreq : ∃ v : V, { j ∈ I | v ∈ S j }.Infinite
    · obtain ⟨v, hv⟩ := hfreq
      have hcard' : ∀ j ∈ { j ∈ I | v ∈ S j }, ((S j).erase v).card ≤ m := fun j hj => by
        have hpos : 0 < (S j).card := Finset.card_pos.2 ⟨v, hj.2⟩
        rw [Finset.card_erase_of_mem hj.2]
        have := hcard j hj.1
        omega
      obtain ⟨J, R', hJI', hJinf, hJ⟩ := ih { j ∈ I | v ∈ S j } (fun j => (S j).erase v) hv hcard'
      refine ⟨J, insert v R', fun j hj => (hJI' hj).1, hJinf, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
      have hv1 : v ∈ S j₁ := (hJI' hj₁).2
      have hv2 : v ∈ S j₂ := (hJI' hj₂).2
      have heq := hJ j₁ hj₁ j₂ hj₂ hne
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [hv1, hv2]
      · have : w ∈ (S j₁).erase v ∩ (S j₂).erase v ↔ w ∈ R' := by rw [heq]
        simpa [hwv] using this
    · push Not at hfreq
      have hnext : ∀ (U : Finset V) (T : Finset ℕ), ∃ j ∈ I, j ∉ T ∧ Disjoint (S j) U := by
        intro U T
        let bad : Set ℕ := (T : Set ℕ) ∪ ⋃ v ∈ (U : Set V), { j ∈ I | v ∈ S j }
        have hbad_fin : bad.Finite :=
          (T.finite_toSet).union (U.finite_toSet.biUnion fun v _ => hfreq v)
        obtain ⟨j, hjI, hjbad⟩ := (hI.sdiff hbad_fin).nonempty
        refine ⟨j, hjI, fun h => hjbad (Or.inl h), ?_⟩
        rw [Finset.disjoint_left]
        intro v hvS hvU
        exact hjbad (Or.inr (Set.mem_biUnion hvU ⟨hjI, hvS⟩))
      let build : (n : ℕ) → { g : Fin n → ℕ //
          (∀ i, g i ∈ I) ∧ Function.Injective g ∧
          ∀ i j, i ≠ j → Disjoint (S (g i)) (S (g j)) } :=
        Nat.rec ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ fun n ih =>
          let U : Finset V := Finset.univ.biUnion fun i => S (ih.1 i)
          let T : Finset ℕ := Finset.univ.image ih.1
          let hex := hnext U T
          let j : ℕ := hex.choose
          have hjI : j ∈ I := hex.choose_spec.1
          have hjT : j ∉ T := hex.choose_spec.2.1
          have hjU : Disjoint (S j) U := hex.choose_spec.2.2
          ⟨Fin.snoc (α := fun _ => ℕ) ih.1 j,
            fun i => Fin.lastCases (by simpa using hjI) (fun i' => by simpa using ih.2.1 i') i,
            fun i₁ i₂ => by
              refine Fin.lastCases ?_ (fun i₁' => ?_) i₁ <;> refine Fin.lastCases ?_ (fun i₂' => ?_) i₂
              · intro _; rfl
              · intro heq
                rw [Fin.snoc_last, Fin.snoc_castSucc] at heq
                exact False.elim (hjT (Finset.mem_image.2 ⟨i₂', Finset.mem_univ _, heq.symm⟩))
              · intro heq
                rw [Fin.snoc_castSucc, Fin.snoc_last] at heq
                exact False.elim (hjT (Finset.mem_image.2 ⟨i₁', Finset.mem_univ _, heq⟩))
              · intro heq
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
                exact congrArg Fin.castSucc (ih.2.2.1 heq),
            fun i₁ i₂ => by
              refine Fin.lastCases ?_ (fun i₁' => ?_) i₁ <;> refine Fin.lastCases ?_ (fun i₂' => ?_) i₂
              · intro hne; exact False.elim (hne rfl)
              · intro _
                rw [Fin.snoc_last, Fin.snoc_castSucc]
                exact Finset.disjoint_of_subset_right
                  (Finset.subset_biUnion_of_mem (fun i => S (ih.1 i)) (Finset.mem_univ i₂')) hjU
              · intro _
                rw [Fin.snoc_castSucc, Fin.snoc_last]
                exact (Finset.disjoint_of_subset_right
                  (Finset.subset_biUnion_of_mem (fun i => S (ih.1 i)) (Finset.mem_univ i₁')) hjU).symm
              · intro hne
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact ih.2.2.2 i₁' i₂' (fun h => hne (congrArg Fin.castSucc h))⟩
      have hcompat : ∀ n m : ℕ, (h : n ≤ m) → ∀ i : Fin n,
          (build m).1 (Fin.castLE h i) = (build n).1 i := by
        intro n m h
        induction h with
        | refl => intro i; rfl
        | @step k hk ih =>
          intro i
          have hcast : Fin.castLE (Nat.le_succ_of_le hk) i = (Fin.castLE hk i).castSucc := Fin.ext rfl
          rw [hcast]
          exact (Fin.snoc_castSucc (α := fun _ => ℕ) _ (build k).1 (Fin.castLE hk i)).trans (ih i)
      let f : ℕ → ℕ := fun n => (build (n + 1)).1 (Fin.last n)
      have hf_inj : Function.Injective f := by
        intro a b hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have h1 := hcompat (a + 1) (b + 1) (Nat.succ_le_succ hlt.le) (Fin.last a)
          have h2 := (build (b + 1)).2.2.1 (h1.trans hab)
          simp [Fin.ext_iff] at h2; omega
        · rfl
        · have h1 := hcompat (b + 1) (a + 1) (Nat.succ_le_succ hgt.le) (Fin.last b)
          have h2 := (build (a + 1)).2.2.1 (h1.trans hab.symm)
          simp [Fin.ext_iff] at h2; omega
      refine ⟨Set.range f, ∅, ?_, Set.infinite_range_of_injective hf_inj, ?_⟩
      · rintro _ ⟨n, rfl⟩; exact (build (n + 1)).2.1 (Fin.last n)
      · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
        have hab : a ≠ b := fun h => hne (congrArg f h)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have h1 := hcompat (a + 1) (b + 1) (Nat.succ_le_succ hlt.le) (Fin.last a)
          have hd := (build (b + 1)).2.2.2 (Fin.castLE (Nat.succ_le_succ hlt.le) (Fin.last a))
            (Fin.last b) (by simp [Fin.ext_iff]; omega)
          rw [h1] at hd
          exact Finset.disjoint_iff_inter_eq_empty.1 hd
        · have h1 := hcompat (b + 1) (a + 1) (Nat.succ_le_succ hgt.le) (Fin.last b)
          have hd := (build (a + 1)).2.2.2 (Fin.last a)
            (Fin.castLE (Nat.succ_le_succ hgt.le) (Fin.last b)) (by simp [Fin.ext_iff]; omega)
          rw [h1] at hd
          exact Finset.disjoint_iff_inter_eq_empty.1 hd

private lemma infinite_pigeonhole {β : Type} [Finite β] {I : Set ℕ} (hI : I.Infinite)
    (c : ℕ → β) : ∃ (b : β) (J : Set ℕ), J ⊆ I ∧ J.Infinite ∧ ∀ j ∈ J, c j = b := by
  by_contra h
  push Not at h
  have hfin : ∀ b : β, (I ∩ c ⁻¹' {b}).Finite := fun b => by
    by_contra hinf
    obtain ⟨j, hj, hne⟩ := h b (I ∩ c ⁻¹' {b}) Set.inter_subset_left hinf
    exact hne hj.2
  have hsub : I ⊆ ⋃ b : β, I ∩ c ⁻¹' {b} := fun j hj =>
    Set.mem_iUnion.2 ⟨c j, hj, rfl⟩
  exact hI ((Set.finite_iUnion hfin).subset hsub)

private lemma simultaneous_realize {V : Type} [DecidableEq V] (G : SimpleGraph V) (hG : IsRandom G)
    {n m : ℕ} {R : Finset V} {F : Finset ℕ} {a : ℕ → Fin m → V} {j0 : ℕ} (hj0 : j0 ∈ F)
    (hdelta : ∀ j₁ ∈ F, ∀ j₂ ∈ F, j₁ ≠ j₂ →
      Finset.univ.image (a j₁) ∩ Finset.univ.image (a j₂) = R)
    (heq_b : ∀ j ∈ F, ∀ l₁ l₂ : Fin m, a j l₁ = a j l₂ ↔ a j0 l₁ = a j0 l₂)
    (hadj_b : ∀ j ∈ F, ∀ l₁ l₂ : Fin m, G.Adj (a j l₁) (a j l₂) ↔ G.Adj (a j0 l₁) (a j0 l₂))
    (hroot : ∀ j ∈ F, ∀ l : Fin m, a j l ∈ R ↔ a j0 l ∈ R)
    (hroot_eq : ∀ j ∈ F, ∀ l : Fin m, a j0 l ∈ R → a j l = a j0 l)
    (c : Fin n → V)
    (havoid : ∀ (i : Fin n) (l : Fin m), c i = a j0 l → a j0 l ∈ R) :
    ∃ c' : Fin n → V, ∀ j ∈ F, SameType G (Sum.elim c (a j0)) (Sum.elim c' (a j)) := by
  classical
  have build : ∀ k : ℕ, (hk : k ≤ n) →
      ∃ g : Fin k → V,
        (∀ i₁ i₂ : Fin k, g i₁ = g i₂ ↔ c (Fin.castLE hk i₁) = c (Fin.castLE hk i₂)) ∧
        (∀ i₁ i₂ : Fin k, G.Adj (g i₁) (g i₂) ↔ G.Adj (c (Fin.castLE hk i₁)) (c (Fin.castLE hk i₂))) ∧
        (∀ j ∈ F, ∀ (i : Fin k) (l : Fin m), g i = a j l ↔ c (Fin.castLE hk i) = a j0 l) ∧
        (∀ j ∈ F, ∀ (i : Fin k) (l : Fin m), G.Adj (g i) (a j l) ↔ G.Adj (c (Fin.castLE hk i)) (a j0 l)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ n := Nat.le_of_succ_le hk1
      obtain ⟨g, hgeq, hgadj, hga_eq, hga_adj⟩ := ih hk
      let ik : Fin n := ⟨k, hk1⟩
      have hlast_eq : Fin.castLE hk1 (Fin.last k) = ik := Fin.ext rfl
      have hcs_eq : ∀ i' : Fin k, Fin.castLE hk1 i'.castSucc = Fin.castLE hk i' := fun _ => Fin.ext rfl
      by_cases hprev : ∃ i' : Fin k, c ik = c (Fin.castLE hk i')
      · let i' : Fin k := hprev.choose
        have hi' : c ik = c (Fin.castLE hk i') := hprev.choose_spec
        refine ⟨Fin.snoc (α := fun _ => V) g (g i'), ?_, ?_, ?_, ?_⟩
        · intro p q
          refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
          · simp
          · rw [Fin.snoc_last, Fin.snoc_castSucc, hlast_eq, hcs_eq]
            exact (hgeq i' q').trans (by rw [← hi'])
          · rw [Fin.snoc_castSucc, Fin.snoc_last, hcs_eq, hlast_eq]
            exact (hgeq p' i').trans (by rw [← hi'])
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcs_eq, hcs_eq]; exact hgeq p' q'
        · intro p q
          refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
          · simp
          · rw [Fin.snoc_last, Fin.snoc_castSucc, hlast_eq, hcs_eq]
            exact (hgadj i' q').trans (by rw [← hi'])
          · rw [Fin.snoc_castSucc, Fin.snoc_last, hcs_eq, hlast_eq]
            exact (hgadj p' i').trans (by rw [← hi'])
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcs_eq, hcs_eq]; exact hgadj p' q'
        · intro j hj p l
          refine Fin.lastCases ?_ (fun p' => ?_) p
          · rw [Fin.snoc_last, hlast_eq]
            exact (hga_eq j hj i' l).trans (by rw [← hi'])
          · rw [Fin.snoc_castSucc, hcs_eq]; exact hga_eq j hj p' l
        · intro j hj p l
          refine Fin.lastCases ?_ (fun p' => ?_) p
          · rw [Fin.snoc_last, hlast_eq]
            exact (hga_adj j hj i' l).trans (by rw [← hi'])
          · rw [Fin.snoc_castSucc, hcs_eq]; exact hga_adj j hj p' l
      · push Not at hprev
        by_cases hhit : ∃ l : Fin m, c ik = a j0 l
        · obtain ⟨l0, hl0⟩ := hhit
          have hl0R : a j0 l0 ∈ R := havoid ik l0 hl0
          have hval : ∀ j ∈ F, a j l0 = c ik := fun j hj => (hroot_eq j hj l0 hl0R).trans hl0.symm
          refine ⟨Fin.snoc (α := fun _ => V) g (c ik), ?_, ?_, ?_, ?_⟩
          · intro p q
            refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
            · simp
            · rw [Fin.snoc_last, Fin.snoc_castSucc, hlast_eq, hcs_eq, ← hval j0 hj0, eq_comm]
              exact (hga_eq j0 hj0 q' l0).trans (by rw [← hl0, eq_comm])
            · rw [Fin.snoc_castSucc, Fin.snoc_last, hcs_eq, hlast_eq, ← hval j0 hj0]
              exact (hga_eq j0 hj0 p' l0).trans (by rw [← hl0])
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcs_eq, hcs_eq]; exact hgeq p' q'
          · intro p q
            refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
            · simp
            · rw [Fin.snoc_last, Fin.snoc_castSucc, hlast_eq, hcs_eq, ← hval j0 hj0, G.adj_comm]
              exact (hga_adj j0 hj0 q' l0).trans (by rw [← hl0, G.adj_comm])
            · rw [Fin.snoc_castSucc, Fin.snoc_last, hcs_eq, hlast_eq, ← hval j0 hj0]
              exact (hga_adj j0 hj0 p' l0).trans (by rw [← hl0])
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcs_eq, hcs_eq]; exact hgadj p' q'
          · intro j hj p l
            refine Fin.lastCases ?_ (fun p' => ?_) p
            · rw [Fin.snoc_last, hlast_eq, ← hval j hj, heq_b j hj l0 l]
              rw [hroot_eq j hj l0 hl0R]
            · rw [Fin.snoc_castSucc, hcs_eq]; exact hga_eq j hj p' l
          · intro j hj p l
            refine Fin.lastCases ?_ (fun p' => ?_) p
            · rw [Fin.snoc_last, hlast_eq, ← hval j hj, hadj_b j hj l0 l]
              rw [hroot_eq j hj l0 hl0R]
            · rw [Fin.snoc_castSucc, hcs_eq]; exact hga_adj j hj p' l
        · push Not at hhit
          let pairsA : Finset V :=
            ((F ×ˢ (Finset.univ : Finset (Fin m))).filter fun jl => G.Adj (c ik) (a j0 jl.2)).image
              (fun jl => a jl.1 jl.2)
          let pairsB : Finset V :=
            ((F ×ˢ (Finset.univ : Finset (Fin m))).filter fun jl => ¬ G.Adj (c ik) (a j0 jl.2)).image
              (fun jl => a jl.1 jl.2)
          let prevA : Finset V := (Finset.univ.filter fun i' : Fin k => G.Adj (c ik) (c (Fin.castLE hk i'))).image g
          let prevB : Finset V := (Finset.univ.filter fun i' : Fin k => ¬ G.Adj (c ik) (c (Fin.castLE hk i'))).image g
          let A : Finset V := pairsA ∪ prevA
          let B : Finset V := pairsB ∪ prevB
          have hpair_eq : ∀ {j₁ j₂ : ℕ} {l₁ l₂ : Fin m}, j₁ ∈ F → j₂ ∈ F →
              a j₁ l₁ = a j₂ l₂ → a j0 l₁ = a j0 l₂ := by
            intro j₁ j₂ l₁ l₂ hj₁ hj₂ heq
            by_cases hjj : j₁ = j₂
            · subst hjj; exact (heq_b j₁ hj₁ l₁ l₂).1 heq
            · have hm1 : a j₁ l₁ ∈ Finset.univ.image (a j₁) ∩ Finset.univ.image (a j₂) :=
                Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨l₁, Finset.mem_univ _, rfl⟩,
                  Finset.mem_image.2 ⟨l₂, Finset.mem_univ _, heq.symm⟩⟩
              rw [hdelta j₁ hj₁ j₂ hj₂ hjj] at hm1
              have h1R : a j0 l₁ ∈ R := (hroot j₁ hj₁ l₁).1 hm1
              have h2R : a j0 l₂ ∈ R := (hroot j₂ hj₂ l₂).1 (heq ▸ hm1)
              rw [← hroot_eq j₁ hj₁ l₁ h1R, ← hroot_eq j₂ hj₂ l₂ h2R, heq]
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro v hvA hvB
            rcases Finset.mem_union.1 hvA with h1 | h1 <;> rcases Finset.mem_union.1 hvB with h2 | h2
            · obtain ⟨⟨j₁, l₁⟩, h₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨⟨j₂, l₂⟩, h₂, heq⟩ := Finset.mem_image.1 h2
              simp at h₁ h₂
              have := hpair_eq h₂.1 h₁.1 heq
              exact h₂.2 (this ▸ h₁.2)
            · obtain ⟨⟨j₁, l₁⟩, h₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨i', hi', heq⟩ := Finset.mem_image.1 h2
              simp at h₁ hi'
              have hce := (hga_eq j₁ h₁.1 i' l₁).1 heq
              exact hi' (hce ▸ h₁.2)
            · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨⟨j₂, l₂⟩, h₂, heq⟩ := Finset.mem_image.1 h2
              simp at hi' h₂
              have hce := (hga_eq j₂ h₂.1 i' l₂).1 heq.symm
              exact h₂.2 (hce ▸ hi')
            · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.1 h2
              simp at hi₁ hi₂
              have hce := (hgeq i₂ i₁).1 heq
              exact hi₂ (hce ▸ hi₁)
          obtain ⟨z, hzA, hzB, hAz, hBz⟩ := hG A B hdisj
          have hz_ne_g : ∀ i' : Fin k, z ≠ g i' := fun i' h => by
            by_cases ha : G.Adj (c ik) (c (Fin.castLE hk i'))
            · exact hzA (h ▸ Finset.mem_union_right _ (Finset.mem_image.2 ⟨i', by simp [ha], rfl⟩))
            · exact hzB (h ▸ Finset.mem_union_right _ (Finset.mem_image.2 ⟨i', by simp [ha], rfl⟩))
          have hz_ne_a : ∀ j ∈ F, ∀ l : Fin m, z ≠ a j l := fun j hj l h => by
            by_cases ha : G.Adj (c ik) (a j0 l)
            · exact hzA (h ▸ Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), by simp [hj, ha], rfl⟩))
            · exact hzB (h ▸ Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), by simp [hj, ha], rfl⟩))
          have hz_adj_g : ∀ i' : Fin k, G.Adj z (g i') ↔ G.Adj (c ik) (c (Fin.castLE hk i')) := fun i' => by
            constructor
            · intro h; by_contra hn
              exact hBz (g i') (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i', by simp [hn], rfl⟩))
                ((G.adj_comm _ _).1 h)
            · intro h
              exact (G.adj_comm _ _).1 (hAz (g i') (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i', by simp [h], rfl⟩)))
          have hz_adj_a : ∀ j ∈ F, ∀ l : Fin m, G.Adj z (a j l) ↔ G.Adj (c ik) (a j0 l) := fun j hj l => by
            constructor
            · intro h; by_contra hn
              exact hBz (a j l) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), by simp [hj, hn], rfl⟩))
                ((G.adj_comm _ _).1 h)
            · intro h
              exact (G.adj_comm _ _).1 (hAz (a j l) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), by simp [hj, h], rfl⟩)))
          refine ⟨Fin.snoc (α := fun _ => V) g z, ?_, ?_, ?_, ?_⟩
          · intro p q
            refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
            · simp
            · rw [Fin.snoc_last, Fin.snoc_castSucc, hlast_eq, hcs_eq]
              exact ⟨fun h => False.elim (hz_ne_g q' h), fun h => False.elim (hprev q' h)⟩
            · rw [Fin.snoc_castSucc, Fin.snoc_last, hcs_eq, hlast_eq]
              exact ⟨fun h => False.elim (hz_ne_g p' h.symm), fun h => False.elim (hprev p' h.symm)⟩
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcs_eq, hcs_eq]; exact hgeq p' q'
          · intro p q
            refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
            · simp
            · rw [Fin.snoc_last, Fin.snoc_castSucc, hlast_eq, hcs_eq]
              exact hz_adj_g q'
            · rw [Fin.snoc_castSucc, Fin.snoc_last, hcs_eq, hlast_eq]
              exact (G.adj_comm _ _).trans ((hz_adj_g p').trans (G.adj_comm _ _))
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcs_eq, hcs_eq]; exact hgadj p' q'
          · intro j hj p l
            refine Fin.lastCases ?_ (fun p' => ?_) p
            · rw [Fin.snoc_last, hlast_eq]
              exact ⟨fun h => False.elim (hz_ne_a j hj l h), fun h => False.elim (hhit l h)⟩
            · rw [Fin.snoc_castSucc, hcs_eq]; exact hga_eq j hj p' l
          · intro j hj p l
            refine Fin.lastCases ?_ (fun p' => ?_) p
            · rw [Fin.snoc_last, hlast_eq]; exact hz_adj_a j hj l
            · rw [Fin.snoc_castSucc, hcs_eq]; exact hga_adj j hj p' l
  obtain ⟨c', hc_eq, hc_adj, hca_eq, hca_adj⟩ := build n le_rfl
  refine ⟨c', fun j hj => ⟨?_, ?_⟩⟩
  · intro p q
    cases p <;> cases q
    · exact (hc_eq _ _).symm
    · exact (hca_eq j hj _ _).symm
    · exact eq_comm.trans ((hca_eq j hj _ _).symm.trans eq_comm)
    · exact (heq_b j hj _ _).symm
  · intro p q
    cases p <;> cases q
    · exact (hc_adj _ _).symm
    · exact (hca_adj j hj _ _).symm
    · exact (G.adj_comm _ _).trans ((hca_adj j hj _ _).symm.trans (G.adj_comm _ _))
    · exact (hadj_b j hj _ _).symm

private lemma no_treeProperty {V : Type} (G : SimpleGraph V) (hG : IsRandom G)
    (n m : ℕ) (φ : Language.graph.Formula (Fin n ⊕ Fin m)) :
    ¬ TreeProperty (Holds G φ) := by
  classical
  rintro ⟨k, a, hincon, hcons⟩
  have hstep : ∀ (s : List ℕ) (U : Finset V),
      ∃ (j0 : ℕ) (R : Finset V) (J : Set ℕ),
        j0 ∈ J ∧ J.Infinite ∧
        Disjoint (Finset.univ.image (a (s ++ [j0])) \ R) U ∧
        (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
          Finset.univ.image (a (s ++ [j₁])) ∩ Finset.univ.image (a (s ++ [j₂])) = R) ∧
        (∀ j ∈ J, ∀ l₁ l₂ : Fin m, a (s ++ [j]) l₁ = a (s ++ [j]) l₂ ↔ a (s ++ [j0]) l₁ = a (s ++ [j0]) l₂) ∧
        (∀ j ∈ J, ∀ l₁ l₂ : Fin m, G.Adj (a (s ++ [j]) l₁) (a (s ++ [j]) l₂) ↔ G.Adj (a (s ++ [j0]) l₁) (a (s ++ [j0]) l₂)) ∧
        (∀ j ∈ J, ∀ l : Fin m, a (s ++ [j]) l ∈ R ↔ a (s ++ [j0]) l ∈ R) ∧
        (∀ j ∈ J, ∀ l : Fin m, a (s ++ [j0]) l ∈ R → a (s ++ [j]) l = a (s ++ [j0]) l) := by
    intro s U
    obtain ⟨I₁, R, _, hI₁_inf, hdelta⟩ := delta_system m Set.univ
      (fun j => Finset.univ.image (a (s ++ [j]))) Set.infinite_univ
      (fun j _ => Finset.card_image_le.trans (by simp))
    let color : ℕ →
        (Fin m → Fin m → Bool) × (Fin m → Fin m → Bool) × (Fin m → Option { r : V // r ∈ R }) :=
      fun j =>
        (fun l₁ l₂ => decide (a (s ++ [j]) l₁ = a (s ++ [j]) l₂),
         fun l₁ l₂ => decide (G.Adj (a (s ++ [j]) l₁) (a (s ++ [j]) l₂)),
         fun l => if h : a (s ++ [j]) l ∈ R then some ⟨a (s ++ [j]) l, h⟩ else none)
    obtain ⟨col, J, hJI₁, hJinf, hJcol⟩ := infinite_pigeonhole hI₁_inf color
    have hbad_fin : { j ∈ J | ¬ Disjoint (Finset.univ.image (a (s ++ [j])) \ R) U }.Finite := by
      have hsub : { j ∈ J | ¬ Disjoint (Finset.univ.image (a (s ++ [j])) \ R) U } ⊆
          ⋃ u ∈ (U : Set V), { j ∈ J | u ∈ Finset.univ.image (a (s ++ [j])) \ R } := by
        intro j ⟨hjJ, hnd⟩
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨u, hu1, hu2⟩ := hnd
        exact Set.mem_biUnion hu2 ⟨hjJ, hu1⟩
      refine (U.finite_toSet.biUnion fun u _ => ?_).subset hsub
      refine Set.Subsingleton.finite fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      have hmem : u ∈ Finset.univ.image (a (s ++ [j₁])) ∩ Finset.univ.image (a (s ++ [j₂])) :=
        Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hj₁.2).1, (Finset.mem_sdiff.1 hj₂.2).1⟩
      rw [hdelta j₁ (hJI₁ hj₁.1) j₂ (hJI₁ hj₂.1) hne] at hmem
      exact (Finset.mem_sdiff.1 hj₁.2).2 hmem
    obtain ⟨j0, hj0J, hj0_good⟩ := (hJinf.sdiff hbad_fin).nonempty
    have hj0_disj : Disjoint (Finset.univ.image (a (s ++ [j0])) \ R) U := by
      by_contra hnd; exact hj0_good ⟨hj0J, hnd⟩
    refine ⟨j0, R, J, hj0J, hJinf, hj0_disj,
      fun j₁ h1 j₂ h2 hne => hdelta j₁ (hJI₁ h1) j₂ (hJI₁ h2) hne, ?_, ?_, ?_, ?_⟩
    · intro j hj l₁ l₂
      have h := congrFun (congrFun (congrArg Prod.fst ((hJcol j hj).trans (hJcol j0 hj0J).symm)) l₁) l₂
      simpa [color] using h
    · intro j hj l₁ l₂
      have h := congrFun (congrFun (congrArg (fun x => x.2.1) ((hJcol j hj).trans (hJcol j0 hj0J).symm)) l₁) l₂
      simpa [color] using h
    · intro j hj l
      have h := congrFun (congrArg (fun x => x.2.2) ((hJcol j hj).trans (hJcol j0 hj0J).symm)) l
      dsimp only [color] at h
      by_cases h1 : a (s ++ [j]) l ∈ R <;> by_cases h2 : a (s ++ [j0]) l ∈ R <;> simp [h1, h2] at h ⊢
    · intro j hj l hlR
      have h := congrFun (congrArg (fun x => x.2.2) ((hJcol j hj).trans (hJcol j0 hj0J).symm)) l
      dsimp only [color] at h
      rw [dif_pos hlR] at h
      by_cases h1 : a (s ++ [j]) l ∈ R
      · rw [dif_pos h1] at h
        exact congrArg Subtype.val (Option.some.inj h)
      · rw [dif_neg h1] at h; cases h
  let pref (t : ℕ) (f : Fin t → ℕ) (r : ℕ) : List ℕ :=
    (List.range r).map (fun q => if hq : q < t then f ⟨q, hq⟩ else 0)
  let buildBranch : (t : ℕ) →
      { d : (Fin t → ℕ) × (Fin t → Finset V) //
        ∀ i : Fin t, ∃ (R : Finset V) (J : Set ℕ),
          let s := pref t d.1 i.1
          d.1 i ∈ J ∧ J.Infinite ∧
          d.2 i = Finset.univ.image (a (s ++ [d.1 i])) \ R ∧
          (∀ i' : Fin t, i'.1 < i.1 → Disjoint (d.2 i) (d.2 i')) ∧
          (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
            Finset.univ.image (a (s ++ [j₁])) ∩ Finset.univ.image (a (s ++ [j₂])) = R) ∧
          (∀ j ∈ J, ∀ l₁ l₂ : Fin m, a (s ++ [j]) l₁ = a (s ++ [j]) l₂ ↔ a (s ++ [d.1 i]) l₁ = a (s ++ [d.1 i]) l₂) ∧
          (∀ j ∈ J, ∀ l₁ l₂ : Fin m, G.Adj (a (s ++ [j]) l₁) (a (s ++ [j]) l₂) ↔ G.Adj (a (s ++ [d.1 i]) l₁) (a (s ++ [d.1 i]) l₂)) ∧
          (∀ j ∈ J, ∀ l : Fin m, a (s ++ [j]) l ∈ R ↔ a (s ++ [d.1 i]) l ∈ R) ∧
          (∀ j ∈ J, ∀ l : Fin m, a (s ++ [d.1 i]) l ∈ R → a (s ++ [j]) l = a (s ++ [d.1 i]) l) } :=
    Nat.rec
      ⟨(Fin.elim0, Fin.elim0), fun i => i.elim0⟩
      fun t ih =>
        let s : List ℕ := pref t ih.1.1 t
        let U : Finset V := Finset.univ.biUnion ih.1.2
        let hex := hstep s U
        let j0 : ℕ := hex.choose
        let R : Finset V := hex.choose_spec.choose
        let J : Set ℕ := hex.choose_spec.choose_spec.choose
        let hprops := hex.choose_spec.choose_spec.choose_spec
        let g' : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) ih.1.1 j0
        let P' : Fin (t + 1) → Finset V :=
          Fin.snoc (α := fun _ => Finset V) ih.1.2 (Finset.univ.image (a (s ++ [j0])) \ R)
        have hpref_eq : ∀ (r : ℕ), r ≤ t → pref (t + 1) g' r = pref t ih.1.1 r := by
          intro r hr
          dsimp only [pref]
          refine List.map_congr_left fun q hq => ?_
          have hqt : q < t := lt_of_lt_of_le (List.mem_range.1 hq) hr
          have hqt1 : q < t + 1 := Nat.lt_succ_of_lt hqt
          rw [dif_pos hqt1, dif_pos hqt]
          exact Fin.snoc_castSucc (α := fun _ => ℕ) j0 ih.1.1 ⟨q, hqt⟩
        ⟨(g', P'), fun i =>
          Fin.lastCases (by
            refine ⟨R, J, ?_⟩
            have hglast : g' (Fin.last t) = j0 := Fin.snoc_last (α := fun _ => ℕ) j0 ih.1.1
            have hPlast : P' (Fin.last t) = Finset.univ.image (a (s ++ [j0])) \ R :=
              Fin.snoc_last (α := fun _ => Finset V) _ ih.1.2
            have hs_eq : pref (t + 1) g' (Fin.last t).1 = s := hpref_eq t le_rfl
            change g' (Fin.last t) ∈ J ∧ J.Infinite ∧
              P' (Fin.last t) = Finset.univ.image (a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)])) \ R ∧
              (∀ i' : Fin (t + 1), i'.1 < (Fin.last t).1 → Disjoint (P' (Fin.last t)) (P' i')) ∧
              (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
                Finset.univ.image (a (pref (t + 1) g' (Fin.last t).1 ++ [j₁])) ∩
                  Finset.univ.image (a (pref (t + 1) g' (Fin.last t).1 ++ [j₂])) = R) ∧
              (∀ j ∈ J, ∀ l₁ l₂ : Fin m,
                a (pref (t + 1) g' (Fin.last t).1 ++ [j]) l₁ = a (pref (t + 1) g' (Fin.last t).1 ++ [j]) l₂ ↔
                a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l₁ =
                  a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l₂) ∧
              (∀ j ∈ J, ∀ l₁ l₂ : Fin m,
                G.Adj (a (pref (t + 1) g' (Fin.last t).1 ++ [j]) l₁) (a (pref (t + 1) g' (Fin.last t).1 ++ [j]) l₂) ↔
                G.Adj (a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l₁)
                  (a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l₂)) ∧
              (∀ j ∈ J, ∀ l : Fin m,
                a (pref (t + 1) g' (Fin.last t).1 ++ [j]) l ∈ R ↔
                a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l ∈ R) ∧
              (∀ j ∈ J, ∀ l : Fin m,
                a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l ∈ R →
                a (pref (t + 1) g' (Fin.last t).1 ++ [j]) l =
                  a (pref (t + 1) g' (Fin.last t).1 ++ [g' (Fin.last t)]) l)
            rw [hglast, hPlast, hs_eq]
            refine ⟨hprops.1, hprops.2.1, rfl, fun i' hi' => ?_, hprops.2.2.2.1,
              hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2.1, hprops.2.2.2.2.2.2.2⟩
            have : i' = Fin.castSucc ⟨i'.1, hi'⟩ := Fin.ext rfl
            rw [this, show P' (Fin.castSucc ⟨i'.1, hi'⟩) = ih.1.2 ⟨i'.1, hi'⟩ from
              Fin.snoc_castSucc (α := fun _ => Finset V) _ ih.1.2 ⟨i'.1, hi'⟩]
            exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem ih.1.2 (Finset.mem_univ _)) hprops.2.2.1)
          (fun i' => by
            obtain ⟨R', J', h'⟩ := ih.2 i'
            refine ⟨R', J', ?_⟩
            have hgi : g' i'.castSucc = ih.1.1 i' :=
              Fin.snoc_castSucc (α := fun _ => ℕ) j0 ih.1.1 i'
            have hPi : P' i'.castSucc = ih.1.2 i' :=
              Fin.snoc_castSucc (α := fun _ => Finset V) _ ih.1.2 i'
            have hs_eq : pref (t + 1) g' i'.castSucc.1 = pref t ih.1.1 i'.1 :=
              hpref_eq i'.1 i'.2.le
            change g' i'.castSucc ∈ J' ∧ J'.Infinite ∧
              P' i'.castSucc = Finset.univ.image (a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc])) \ R' ∧
              (∀ i'' : Fin (t + 1), i''.1 < i'.castSucc.1 → Disjoint (P' i'.castSucc) (P' i'')) ∧
              (∀ j₁ ∈ J', ∀ j₂ ∈ J', j₁ ≠ j₂ →
                Finset.univ.image (a (pref (t + 1) g' i'.castSucc.1 ++ [j₁])) ∩
                  Finset.univ.image (a (pref (t + 1) g' i'.castSucc.1 ++ [j₂])) = R') ∧
              (∀ j ∈ J', ∀ l₁ l₂ : Fin m,
                a (pref (t + 1) g' i'.castSucc.1 ++ [j]) l₁ = a (pref (t + 1) g' i'.castSucc.1 ++ [j]) l₂ ↔
                a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l₁ =
                  a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l₂) ∧
              (∀ j ∈ J', ∀ l₁ l₂ : Fin m,
                G.Adj (a (pref (t + 1) g' i'.castSucc.1 ++ [j]) l₁) (a (pref (t + 1) g' i'.castSucc.1 ++ [j]) l₂) ↔
                G.Adj (a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l₁)
                  (a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l₂)) ∧
              (∀ j ∈ J', ∀ l : Fin m,
                a (pref (t + 1) g' i'.castSucc.1 ++ [j]) l ∈ R' ↔
                a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l ∈ R') ∧
              (∀ j ∈ J', ∀ l : Fin m,
                a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l ∈ R' →
                a (pref (t + 1) g' i'.castSucc.1 ++ [j]) l =
                  a (pref (t + 1) g' i'.castSucc.1 ++ [g' i'.castSucc]) l)
            rw [hgi, hPi, hs_eq]
            refine ⟨h'.1, h'.2.1, h'.2.2.1, fun i'' hi'' => ?_, h'.2.2.2.2.1,
              h'.2.2.2.2.2.1, h'.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.2.2⟩
            have hi''t : i''.1 < t := lt_trans hi'' i'.2
            have : i'' = Fin.castSucc ⟨i''.1, hi''t⟩ := Fin.ext rfl
            rw [this, show P' (Fin.castSucc ⟨i''.1, hi''t⟩) = ih.1.2 ⟨i''.1, hi''t⟩ from
              Fin.snoc_castSucc (α := fun _ => Finset V) _ ih.1.2 ⟨i''.1, hi''t⟩]
            exact h'.2.2.2.1 ⟨i''.1, hi''t⟩ hi'')
          i⟩
  let d := buildBranch (n + 1)
  let g : ℕ → ℕ := fun r => if hr : r < n + 1 then d.1.1 ⟨r, hr⟩ else 0
  obtain ⟨c, hc⟩ := hcons g (n + 1)
  have hmiss : ∃ i : Fin (n + 1), Disjoint (Finset.univ.image c) (d.1.2 i) := by
    by_contra hall
    push Not at hall
    have hdisj : Pairwise fun i j : Fin (n + 1) => Disjoint (d.1.2 i) (d.1.2 j) := by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · obtain ⟨_, _, _, _, _, hd, _⟩ := d.2 j
        exact (hd i hlt).symm
      · obtain ⟨_, _, _, _, _, hd, _⟩ := d.2 i
        exact hd j hgt
    have hpick : ∀ i : Fin (n + 1), ∃ x : Fin n, c x ∈ d.1.2 i := fun i => by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 (hall i)
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv1
      exact ⟨x, hv2⟩
    choose f hf using hpick
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) (hf i) (hij ▸ hf j)
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  obtain ⟨i, hi_disj⟩ := hmiss
  obtain ⟨R, J, hjiJ, hJinf, hPi, _, hdelta, heq_b, hadj_b, hroot, hroot_eq⟩ := d.2 i
  let s : List ℕ := pref (n + 1) d.1.1 i.1
  have hrange_eq : (List.range (i.1 + 1)).map g = s ++ [d.1.1 i] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hgi : g i.1 = d.1.1 i := by dsimp [g]; rw [if_pos i.2]
    rw [hgi]
  have hci : Holds G φ c (a (s ++ [d.1.1 i])) := by
    rw [← hrange_eq]; exact hc i.1 i.2
  have havoid : ∀ (x : Fin n) (l : Fin m), c x = a (s ++ [d.1.1 i]) l → a (s ++ [d.1.1 i]) l ∈ R := by
    intro x l hx
    by_contra hnR
    have hmemP : a (s ++ [d.1.1 i]) l ∈ d.1.2 i := by
      rw [hPi]; exact Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩, hnR⟩
    exact Finset.disjoint_left.1 hi_disj (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩) hmemP
  obtain ⟨F, hFJ, hFcard⟩ := hJinf.exists_subset_card_eq k
  have ⟨F', hF'J, hF'card, hmem0⟩ : ∃ F' : Finset ℕ, (F' : Set ℕ) ⊆ J ∧ F'.card = k ∧
      (k = 0 ∨ d.1.1 i ∈ F') := by
    by_cases hk0 : k = 0
    · exact ⟨∅, by simp, hk0.symm, Or.inl hk0⟩
    · by_cases hm : d.1.1 i ∈ F
      · exact ⟨F, hFJ, hFcard, Or.inr hm⟩
      · obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
        refine ⟨insert (d.1.1 i) (F.erase e), ?_, ?_, Or.inr (Finset.mem_insert_self _ _)⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact hjiJ
          · exact hFJ (Finset.mem_of_mem_erase hx')
        · rw [Finset.card_insert_of_notMem (fun h => hm (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem he, hFcard]
          omega
  rcases hmem0 with hk0 | hiF'
  · exact hincon s ∅ (by simp [hk0]) ⟨c, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  · obtain ⟨c', hc'⟩ := simultaneous_realize G hG hiF'
      (fun j₁ h1 j₂ h2 hne => hdelta j₁ (hF'J h1) j₂ (hF'J h2) hne)
      (fun j hj => heq_b j (hF'J hj))
      (fun j hj => hadj_b j (hF'J hj))
      (fun j hj => hroot j (hF'J hj))
      (fun j hj => hroot_eq j (hF'J hj))
      c havoid
    refine hincon s F' hF'card ⟨c', fun j hj => ?_⟩
    have hst := hc' j hj
    have hst0 : SameType G (Sum.elim (Sum.elim c (a (s ++ [d.1.1 i]))) Fin.elim0)
        (Sum.elim (Sum.elim c' (a (s ++ [j]))) Fin.elim0) := by
      refine ⟨fun p q => ?_, fun p q => ?_⟩
      · cases p with
        | inl p' => cases q with
          | inl q' => exact hst.1 p' q'
          | inr q' => exact q'.elim0
        | inr p' => exact p'.elim0
      · cases p with
        | inl p' => cases q with
          | inl q' => exact hst.2 p' q'
          | inr q' => exact q'.elim0
        | inr p' => exact p'.elim0
    exact (realize_iff_of_sameType G hG φ hst0).1 hci

theorem solution :
    (∃ G : SimpleGraph ℕ, IsRandom G) ∧
    ∀ (V : Type) (G : SimpleGraph V), IsRandom G →
      (∀ (n m : ℕ) (φ : Language.graph.Formula (Fin n ⊕ Fin m)), ¬ TreeProperty (Holds G φ)) ∧
      ∃ φ : Language.graph.Formula (Fin 1 ⊕ Fin 1), IndependenceProperty (Holds G φ) :=
  ⟨⟨radoGraph, isRandom_radoGraph⟩, fun _ G hG =>
    ⟨no_treeProperty G hG, has_independenceProperty G hG⟩⟩

end OMA.S_mo_306421.Proof

theorem OMA.solution : type_of% @OMA.S_mo_306421.main :=
  OMA.S_mo_306421.Proof.solution
