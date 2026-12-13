import OMAStatements.S_mo_255435
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Countable.Small
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MO255435Proof

open Cardinal Ordinal OMA.S_mo_255435
open scoped Classical

private abbrev W1 := Set.Iio (ω₁ : Ordinal.{0})

private lemma lt_add_one_ord (a : Ordinal.{0}) : a < a + 1 := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ a

private lemma node_ext {s t : Node} (h1 : s.height = t.height) (h2 : s.val = t.val) : s = t := by
  cases s; cases t; cases h1; cases h2; rfl

private noncomputable def restrictVal (f : W1 → ℚ) (α : W1) : W1 → ℚ :=
  fun β => if β < α then f β else 0

private lemma restrictVal_lt {f : W1 → ℚ} {α β : W1} (h : β < α) :
    restrictVal f α β = f β :=
  if_pos h

private lemma restrictVal_ge {f : W1 → ℚ} {α β : W1} (h : α ≤ β) :
    restrictVal f α β = 0 :=
  if_neg (not_lt_of_ge h)

private lemma restrictVal_idem {f : W1 → ℚ} {α β : W1} (h : α ≤ β) :
    restrictVal (restrictVal f β) α = restrictVal f α := by
  funext γ
  by_cases hγ : γ < α
  · rw [restrictVal_lt hγ, restrictVal_lt (lt_of_lt_of_le hγ h), restrictVal_lt hγ]
  · rw [restrictVal_ge (le_of_not_gt hγ), restrictVal_ge (le_of_not_gt hγ)]

private lemma countable_Iio_lt_omega1 (α : W1) : Countable (Set.Iio α) := by
  have hlt : α.1 < (Order.succ (ℵ₀ : Cardinal.{0})).ord := by
    have h1 : (ω₁ : Ordinal.{0}) = (Order.succ (ℵ₀ : Cardinal.{0})).ord := by
      rw [Cardinal.succ_aleph0, ← Cardinal.ord_aleph]
    exact h1 ▸ α.2
  have hcard : α.1.card < Order.succ (ℵ₀ : Cardinal.{0}) := Cardinal.lt_ord.mp hlt
  have hle : α.1.card ≤ (ℵ₀ : Cardinal.{0}) := Order.lt_succ_iff.mp hcard
  have heq : Set.Iio α ≃ Set.Iio α.1 :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, Set.mem_Iio.mpr (lt_trans x.2 α.2)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmk : Cardinal.mk (Set.Iio α) = Cardinal.lift.{1, 0} α.1.card := by
    rw [Cardinal.mk_congr heq, Cardinal.mk_Iio_ordinal]
  have hle_lift : Cardinal.mk (Set.Iio α) ≤ (ℵ₀ : Cardinal.{1}) := by
    rw [hmk, ← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.mpr hle
  exact Cardinal.mk_le_aleph0_iff.mp hle_lift

private lemma not_countable_W1 : ¬ Countable W1 := by
  intro hc
  have hle : Cardinal.mk W1 ≤ (ℵ₀ : Cardinal.{1}) :=
    Cardinal.mk_le_aleph0_iff.mpr hc
  have hmk : Cardinal.mk W1 = Cardinal.lift.{1, 0} (ℵ₁ : Cardinal.{0}) := by
    have h1 : (ω₁ : Ordinal.{0}).card = (ℵ₁ : Cardinal.{0}) := by
      rw [← Cardinal.ord_aleph, Cardinal.card_ord]
    rw [show W1 = Set.Iio (ω₁ : Ordinal.{0}) from rfl, Cardinal.mk_Iio_ordinal, h1]
  rw [hmk, ← Cardinal.lift_aleph0.{1, 0}] at hle
  have hle0 : (ℵ₁ : Cardinal.{0}) ≤ ℵ₀ := Cardinal.lift_le.mp hle
  exact not_lt_of_ge hle0 Cardinal.aleph0_lt_aleph_one

private lemma exists_cofinal_seq {α : W1} (hlim : Order.IsSuccLimit α.1) :
    ∃ seq : ℕ → W1,
      (∀ n, seq n < α) ∧
      (∀ n, seq n < seq (n + 1)) ∧
      (∀ γ < α, ∃ n, γ ≤ seq n) := by
  have : Countable (Set.Iio α) := countable_Iio_lt_omega1 α
  have h0 : (⟨0, lt_trans hlim.bot_lt α.2⟩ : W1) < α := hlim.bot_lt
  have : Nonempty (Set.Iio α) := ⟨⟨⟨0, lt_trans hlim.bot_lt α.2⟩, h0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α)
  let step : Set.Iio α → ℕ → Set.Iio α := fun x k =>
    let m : Ordinal.{0} := max x.1.1 (e k).1.1
    have hm : m < α.1 := max_lt x.2 (e k).2
    have hm1 : m + 1 < α.1 := hlim.add_one_lt hm
    ⟨⟨m + 1, lt_trans hm1 α.2⟩, hm1⟩
  let seqIio : ℕ → Set.Iio α := Nat.rec (e 0) (fun n cur => step cur (n + 1))
  refine ⟨fun n => (seqIio n).1, fun n => (seqIio n).2, ?_, ?_⟩
  · intro n
    show (seqIio n).1.1 < (max (seqIio n).1.1 (e (n + 1)).1.1) + 1
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one_ord _)
  · intro γ hγ
    obtain ⟨n, hn⟩ := he ⟨γ, hγ⟩
    refine ⟨n, ?_⟩
    cases n with
    | zero =>
      show γ.1 ≤ (e 0).1.1
      rw [congrArg (fun x => x.1.1) hn]
    | succ k =>
      show γ.1 ≤ (max (seqIio k).1.1 (e (k + 1)).1.1) + 1
      have hge : (e (k + 1)).1.1 ≤ max (seqIio k).1.1 (e (k + 1)).1.1 := le_max_right _ _
      have hle1 : max (seqIio k).1.1 (e (k + 1)).1.1 ≤
          max (seqIio k).1.1 (e (k + 1)).1.1 + 1 := (lt_add_one_ord _).le
      have hγeq : (e (k + 1)).1.1 = γ.1 := congrArg (fun x => x.1.1) hn
      rw [← hγeq]
      exact hge.trans hle1

private def IsGoodLimitExt (α : W1) (prev : ∀ β < α, Set (W1 → ℚ))
    (γ : W1) (g : W1 → ℚ) (q : ℚ) (f : W1 → ℚ) : Prop :=
  (∀ β, α ≤ β → f β = 0) ∧
  (∀ β < γ, f β = g β) ∧
  (∀ (β : W1) (hβ : β < α), restrictVal f β ∈ prev β hβ) ∧
  (∃ v < q, ∀ β < α, f β ≤ v)

private noncomputable def levelStep (α : W1) (prev : ∀ β < α, Set (W1 → ℚ)) : Set (W1 → ℚ) :=
  if h0 : α.1 = 0 then
    {fun _ => 0}
  else if hsucc : ∃ β : Ordinal.{0}, α.1 = β + 1 then
    let β₀ : Ordinal.{0} := Classical.choose hsucc
    have hβeq : α.1 = β₀ + 1 := Classical.choose_spec hsucc
    have hαlt : α.1 < (ω₁ : Ordinal.{0}) := α.2
    let β : W1 := ⟨β₀, lt_trans (lt_add_one_ord β₀) (hβeq ▸ hαlt)⟩
    have hβα : β < α := show β₀ < α.1 by rw [hβeq]; exact lt_add_one_ord β₀
    {f | ∃ g ∈ prev β hβα, ∃ r : ℚ, (∀ γ < β, g γ < r) ∧ f = Function.update g β r}
  else
    {f | ∃ (γ : W1) (hγα : γ < α) (g : W1 → ℚ), g ∈ prev γ hγα ∧
      ∃ (q : ℚ) (hex : ∃ f', IsGoodLimitExt α prev γ g q f'),
        f = Classical.choose hex}

private noncomputable def levelFn : W1 → Set (W1 → ℚ) :=
  WellFounded.fix (InvImage.wf Subtype.val Ordinal.lt_wf) levelStep

private lemma levelFn_eq (α : W1) :
    levelFn α = levelStep α (fun β _ => levelFn β) :=
  WellFounded.fix_eq (InvImage.wf Subtype.val Ordinal.lt_wf) levelStep α

private structure LevelProps (α : W1) : Prop where
  countable : (levelFn α).Countable
  nonempty : (levelFn α).Nonempty
  zero_ge : ∀ f ∈ levelFn α, ∀ β, α ≤ β → f β = 0
  strictMono : ∀ f ∈ levelFn α, ∀ β γ, β < γ → γ < α → f β < f γ
  bdd : ∀ f ∈ levelFn α, ∃ u : ℚ, ∀ β < α, f β ≤ u
  downward : ∀ f ∈ levelFn α, ∀ β < α, restrictVal f β ∈ levelFn β
  dense : ∀ β < α, ∀ g ∈ levelFn β, ∀ u q : ℚ,
    u < q → (∀ δ < β, g δ ≤ u) →
    ∃ f ∈ levelFn α, (∀ δ < β, f δ = g δ) ∧ ∃ v < q, ∀ δ < α, f δ ≤ v

private lemma levelProps_all (α : W1) : LevelProps α := by
  induction α using WellFounded.induction (InvImage.wf Subtype.val Ordinal.lt_wf) with
  | h α ih =>
    by_cases h0 : α.1 = 0
    · have hEq : levelFn α = {fun _ => 0} := by
        rw [levelFn_eq, levelStep, dif_pos h0]
      have hno_lt : ∀ β : W1, ¬ β < α := fun β hlt => by
        have h1 : β.1 < 0 := h0 ▸ hlt
        exact not_lt_of_ge (bot_le : (0 : Ordinal.{0}) ≤ β.1) h1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hEq]; exact Set.countable_singleton _
      · rw [hEq]; exact Set.singleton_nonempty _
      · intro f hf β _; rw [hEq, Set.mem_singleton_iff] at hf; rw [hf]
      · intro _ _ _ γ _ hγ; exact absurd hγ (hno_lt γ)
      · intro f hf; rw [hEq, Set.mem_singleton_iff] at hf
        exact ⟨0, fun β hβ => absurd hβ (hno_lt β)⟩
      · intro _ _ β hβ; exact absurd hβ (hno_lt β)
      · intro β hβ; exact absurd hβ (hno_lt β)
    · by_cases hsucc : ∃ β : Ordinal.{0}, α.1 = β + 1
      · let β₀ : Ordinal.{0} := Classical.choose hsucc
        have hβeq : α.1 = β₀ + 1 := Classical.choose_spec hsucc
        have hαlt : α.1 < (ω₁ : Ordinal.{0}) := α.2
        let β : W1 := ⟨β₀, lt_trans (lt_add_one_ord β₀) (hβeq ▸ hαlt)⟩
        have hβα : β < α := show β₀ < α.1 by rw [hβeq]; exact lt_add_one_ord β₀
        have hEq : levelFn α =
            {f | ∃ g ∈ levelFn β, ∃ r : ℚ, (∀ γ < β, g γ < r) ∧ f = Function.update g β r} := by
          rw [levelFn_eq, levelStep, dif_neg h0, dif_pos hsucc]
        have hIHβ : LevelProps β := ih β hβα
        have hlt_iff : ∀ γ : W1, γ < α ↔ γ ≤ β := fun γ => by
          change γ.1 < α.1 ↔ γ.1 ≤ β₀
          rw [hβeq, ← Order.succ_eq_add_one, Order.lt_succ_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- countable
          rw [hEq]
          have hsub : {f | ∃ g ∈ levelFn β, ∃ r : ℚ,
              (∀ γ < β, g γ < r) ∧ f = Function.update g β r} ⊆
              (fun p : (levelFn β) × ℚ => Function.update p.1.1 β p.2) '' Set.univ := by
            rintro f ⟨g, hg, r, _, rfl⟩
            exact ⟨⟨⟨g, hg⟩, r⟩, Set.mem_univ _, rfl⟩
          have : Countable (levelFn β) := hIHβ.countable.to_subtype
          exact (Set.countable_univ.image _).mono hsub
        · -- nonempty
          obtain ⟨g, hg⟩ := hIHβ.nonempty
          obtain ⟨u, hu⟩ := hIHβ.bdd g hg
          rw [hEq]
          refine ⟨Function.update g β (u + 1), g, hg, u + 1, ?_, rfl⟩
          intro γ hγ
          exact lt_of_le_of_lt (hu γ hγ) (by linarith)
        · -- zero_ge
          intro f hf γ hγ
          rw [hEq] at hf
          obtain ⟨g, hg, r, _, rfl⟩ := hf
          have hne : γ ≠ β := ne_of_gt (lt_of_lt_of_le hβα hγ)
          rw [Function.update_of_ne hne]
          exact hIHβ.zero_ge g hg γ (le_trans hβα.le hγ)
        · -- strictMono
          intro f hf γ₁ γ₂ h12 h2α
          rw [hEq] at hf
          obtain ⟨g, hg, r, hgr, rfl⟩ := hf
          have h2le : γ₂ ≤ β := (hlt_iff γ₂).mp h2α
          rcases lt_or_eq_of_le h2le with h2lt | rfl
          · have h1lt : γ₁ < β := lt_trans h12 h2lt
            rw [Function.update_of_ne (ne_of_lt h1lt), Function.update_of_ne (ne_of_lt h2lt)]
            exact hIHβ.strictMono g hg γ₁ γ₂ h12 h2lt
          · rw [Function.update_of_ne (ne_of_lt h12), Function.update_self]
            exact hgr γ₁ h12
        · -- bdd
          intro f hf
          rw [hEq] at hf
          obtain ⟨g, hg, r, hgr, rfl⟩ := hf
          refine ⟨r, fun γ hγα => ?_⟩
          rcases lt_or_eq_of_le ((hlt_iff γ).mp hγα) with hlt | rfl
          · rw [Function.update_of_ne (ne_of_lt hlt)]
            exact (hgr γ hlt).le
          · rw [Function.update_self]
        · -- downward
          intro f hf γ hγα
          rw [hEq] at hf
          obtain ⟨g, hg, r, _, rfl⟩ := hf
          have hrestr_β : restrictVal (Function.update g β r) β = g := by
            funext δ
            by_cases hδ : δ < β
            · rw [restrictVal_lt hδ, Function.update_of_ne (ne_of_lt hδ)]
            · rw [restrictVal_ge (le_of_not_gt hδ), hIHβ.zero_ge g hg δ (le_of_not_gt hδ)]
          rcases lt_or_eq_of_le ((hlt_iff γ).mp hγα) with hlt | rfl
          · rw [← restrictVal_idem hlt.le, hrestr_β]
            exact hIHβ.downward g hg γ hlt
          · rwa [hrestr_β]
        · -- dense
          intro γ hγα g hg u q huq hgu
          rcases lt_or_eq_of_le ((hlt_iff γ).mp hγα) with hlt | rfl
          · obtain ⟨g', hg', hagree, v, hvq, hg'v⟩ :=
              hIHβ.dense γ hlt g hg u q huq hgu
            let r : ℚ := (v + q) / 2
            have hvr : v < r := by dsimp [r]; linarith
            have hrq : r < q := by dsimp [r]; linarith
            refine ⟨Function.update g' β r, ?_, ?_, r, hrq, ?_⟩
            · rw [hEq]
              exact ⟨g', hg', r, fun δ hδ => lt_of_le_of_lt (hg'v δ hδ) hvr, rfl⟩
            · intro δ hδ
              rw [Function.update_of_ne (ne_of_lt (lt_trans hδ hlt))]
              exact hagree δ hδ
            · intro δ hδα
              rcases lt_or_eq_of_le ((hlt_iff δ).mp hδα) with hδlt | rfl
              · rw [Function.update_of_ne (ne_of_lt hδlt)]
                exact (lt_of_le_of_lt (hg'v δ hδlt) hvr).le
              · rw [Function.update_self]
          · let r : ℚ := (u + q) / 2
            have hur : u < r := by dsimp [r]; linarith
            have hrq : r < q := by dsimp [r]; linarith
            refine ⟨Function.update g β r, ?_, ?_, r, hrq, ?_⟩
            · rw [hEq]
              exact ⟨g, hg, r, fun δ hδ => lt_of_le_of_lt (hgu δ hδ) hur, rfl⟩
            · intro δ hδ
              rw [Function.update_of_ne (ne_of_lt hδ)]
            · intro δ hδα
              rcases lt_or_eq_of_le ((hlt_iff δ).mp hδα) with hδlt | rfl
              · rw [Function.update_of_ne (ne_of_lt hδlt)]
                exact (lt_of_le_of_lt (hgu δ hδlt) hur).le
              · rw [Function.update_self]
      · -- Limit ordinal case
        have hlim' : Order.IsSuccLimit α.1 := by
          rw [Order.isSuccLimit_iff]
          refine ⟨fun hmin => h0 (le_antisymm (hmin (bot_le : (0 : Ordinal.{0}) ≤ α.1)) bot_le), ?_⟩
          intro b hb
          exact hsucc ⟨b, (Order.succ_eq_add_one b ▸ hb.succ_eq).symm⟩
        have hEq : levelFn α =
            {f | ∃ (γ : W1) (hγα : γ < α) (g : W1 → ℚ), g ∈ levelFn γ ∧
              ∃ (q : ℚ) (hex : ∃ f', IsGoodLimitExt α (fun β _ => levelFn β) γ g q f'),
                f = Classical.choose hex} := by
          rw [levelFn_eq, levelStep, dif_neg h0, dif_neg hsucc]
        have hgood_of_mem : ∀ f ∈ levelFn α,
            ∃ (γ : W1) (_ : γ < α) (g : W1 → ℚ) (_ : g ∈ levelFn γ) (q : ℚ),
              IsGoodLimitExt α (fun β _ => levelFn β) γ g q f := by
          intro f hf
          rw [hEq] at hf
          obtain ⟨γ, hγα, g, hg, q, hex, rfl⟩ := hf
          exact ⟨γ, hγα, g, hg, q, Classical.choose_spec hex⟩
        have hexists_ext : ∀ (γ : W1) (_ : γ < α) (g : W1 → ℚ), g ∈ levelFn γ →
            ∀ u q : ℚ, u < q → (∀ δ < γ, g δ ≤ u) →
            ∃ f, IsGoodLimitExt α (fun β _ => levelFn β) γ g q f := by
          intro γ hγα g hg u q huq hgu
          obtain ⟨seq, hseq_lt, hseq_inc, hseq_cof⟩ := exists_cofinal_seq hlim'
          have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_inc
          obtain ⟨k₀, hk₀⟩ := hseq_cof γ hγα
          let v : ℚ := (u + q) / 2
          have huv : u < v := by dsimp [v]; linarith
          have hvq : v < q := by dsimp [v]; linarith
          let r : ℕ → ℚ := fun k => v - (v - u) / ((k : ℚ) + 2)
          have hr_gt_u : u < r 0 := by
            dsimp [r]
            have : (v - u) / (2 : ℚ) < v - u := by linarith
            linarith
          have hr_lt_v : ∀ k, r k < v := fun k => by
            dsimp [r]
            have hpos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
            have : 0 < (v - u) / ((k : ℚ) + 2) := div_pos (by linarith) hpos
            linarith
          have hr_inc : ∀ k, r k < r (k + 1) := fun k => by
            dsimp [r]
            have h1 : (0 : ℚ) < (k : ℚ) + 2 := by positivity
            have h2 : (k : ℚ) + 2 < ((k + 1 : ℕ) : ℚ) + 2 := by push_cast; linarith
            have hdiv : (v - u) / (((k + 1 : ℕ) : ℚ) + 2) < (v - u) / ((k : ℚ) + 2) :=
              div_lt_div_of_pos_left (by linarith) h1 h2
            linarith
          have hbase : ∃ f₀ ∈ levelFn (seq k₀),
              (∀ δ < γ, f₀ δ = g δ) ∧ ∃ w < r 0, ∀ δ < seq k₀, f₀ δ ≤ w := by
            rcases lt_or_eq_of_le hk₀ with hlt | rfl
            · exact (ih (seq k₀) (hseq_lt k₀)).dense γ hlt g hg u (r 0) hr_gt_u hgu
            · exact ⟨g, hg, fun _ _ => rfl, u, hr_gt_u, hgu⟩
          let ChainT (k : ℕ) :=
            {p : (W1 → ℚ) × ℚ // p.1 ∈ levelFn (seq (k₀ + k)) ∧
              p.2 < r k ∧ ∀ δ < seq (k₀ + k), p.1 δ ≤ p.2}
          let stepChain : ∀ k, ChainT k → ChainT (k + 1) := fun k cur =>
            have hlt_s : seq (k₀ + k) < seq (k₀ + (k + 1)) := hseq_inc (k₀ + k)
            have hex := (ih (seq (k₀ + (k + 1))) (hseq_lt _)).dense
              (seq (k₀ + k)) hlt_s cur.1.1 cur.2.1 cur.1.2 (r (k + 1))
              (lt_trans cur.2.2.1 (hr_inc k)) cur.2.2.2
            let f' := Classical.choose hex
            have hf' := Classical.choose_spec hex
            let w' := Classical.choose hf'.2.2
            have hw' := Classical.choose_spec hf'.2.2
            ⟨⟨f', w'⟩, hf'.1, hw'.1, hw'.2⟩
          let f₀ := Classical.choose hbase
          have hf₀ := Classical.choose_spec hbase
          let w₀ := Classical.choose hf₀.2.2
          have hw₀ := Classical.choose_spec hf₀.2.2
          let init : ChainT 0 := ⟨⟨f₀, w₀⟩, hf₀.1, hw₀.1, hw₀.2⟩
          let chain : ∀ k, ChainT k := Nat.rec init stepChain
          have hchain_step : ∀ k δ, δ < seq (k₀ + k) → (chain (k + 1)).1.1 δ = (chain k).1.1 δ := by
            intro k δ hδ
            have hlt_s : seq (k₀ + k) < seq (k₀ + (k + 1)) := hseq_inc (k₀ + k)
            have hex := (ih (seq (k₀ + (k + 1))) (hseq_lt _)).dense
              (seq (k₀ + k)) hlt_s (chain k).1.1 (chain k).2.1 (chain k).1.2 (r (k + 1))
              (lt_trans (chain k).2.2.1 (hr_inc k)) (chain k).2.2.2
            exact (Classical.choose_spec hex).2.1 δ hδ
          have hchain_agree : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ δ < seq (k₀ + k₁),
              (chain k₂).1.1 δ = (chain k₁).1.1 δ := by
            intro k₁ k₂ hk₁₂
            induction hk₁₂ with
            | refl => intro _ _; rfl
            | step hle ihk =>
              intro δ hδ
              have hδ' : δ < seq (k₀ + _) :=
                lt_of_lt_of_le hδ (hseq_mono.monotone (Nat.add_le_add_left hle k₀))
              rw [hchain_step _ δ hδ', ihk δ hδ]
          let f : W1 → ℚ := fun δ =>
            if hδ : δ < α then
              let k := Classical.choose (hseq_cof δ hδ)
              (chain (k - k₀ + 1)).1.1 δ
            else 0
          have hf_eq_chain : ∀ k δ, δ < seq (k₀ + k) → f δ = (chain k).1.1 δ := by
            intro k δ hδ
            have hδα : δ < α := lt_trans hδ (hseq_lt (k₀ + k))
            dsimp [f]
            rw [dif_pos hδα]
            let m := Classical.choose (hseq_cof δ hδα)
            have hm : δ ≤ seq m := Classical.choose_spec (hseq_cof δ hδα)
            have hδm : δ < seq (k₀ + (m - k₀ + 1)) :=
              lt_of_le_of_lt hm (hseq_mono (by omega))
            rcases le_total k (m - k₀ + 1) with hle | hle
            · exact hchain_agree k (m - k₀ + 1) hle δ hδ
            · exact (hchain_agree (m - k₀ + 1) k hle δ hδm).symm
          refine ⟨f, ?_, ?_, ?_, v, hvq, ?_⟩
          · intro β hβ
            dsimp [f]
            exact dif_neg (not_lt_of_ge hβ)
          · intro δ hδ
            have hδ0 : δ < seq (k₀ + 0) := lt_of_lt_of_le hδ (by simpa using hk₀)
            rw [hf_eq_chain 0 δ hδ0]
            exact hf₀.2.1 δ hδ
          · intro β hβα
            obtain ⟨m, hm⟩ := hseq_cof β hβα
            have hβm : β < seq (k₀ + (m - k₀ + 1)) :=
              lt_of_le_of_lt hm (hseq_mono (by omega))
            have heq_r : restrictVal f β = restrictVal (chain (m - k₀ + 1)).1.1 β := by
              funext δ
              by_cases hδ : δ < β
              · rw [restrictVal_lt hδ, restrictVal_lt hδ, hf_eq_chain _ δ (lt_trans hδ hβm)]
              · rw [restrictVal_ge (le_of_not_gt hδ), restrictVal_ge (le_of_not_gt hδ)]
            rw [heq_r]
            exact (ih (seq (k₀ + (m - k₀ + 1))) (hseq_lt _)).downward _ (chain _).2.1 β hβm
          · intro δ hδα
            obtain ⟨m, hm⟩ := hseq_cof δ hδα
            have hδm : δ < seq (k₀ + (m - k₀ + 1)) :=
              lt_of_le_of_lt hm (hseq_mono (by omega))
            rw [hf_eq_chain (m - k₀ + 1) δ hδm]
            exact le_trans ((chain (m - k₀ + 1)).2.2.2 δ hδm)
              (le_trans (chain (m - k₀ + 1)).2.2.1.le (hr_lt_v _).le)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- countable
          rw [hEq]
          have : Countable (Set.Iio α) := countable_Iio_lt_omega1 α
          have : ∀ γ : Set.Iio α, Countable (levelFn γ.1) :=
            fun γ => (ih γ.1 γ.2).countable.to_subtype
          let F : (Σ γ : Set.Iio α, levelFn γ.1) × ℚ → (W1 → ℚ) := fun p =>
            if hex : ∃ f', IsGoodLimitExt α (fun β _ => levelFn β) p.1.1.1 p.1.2.1 p.2 f' then
              Classical.choose hex
            else fun _ => 0
          have hsub : {f | ∃ (γ : W1) (hγα : γ < α) (g : W1 → ℚ), g ∈ levelFn γ ∧
              ∃ (q : ℚ) (hex : ∃ f', IsGoodLimitExt α (fun β _ => levelFn β) γ g q f'),
                f = Classical.choose hex} ⊆ F '' Set.univ := by
            rintro f ⟨γ, hγα, g, hg, q, hex, rfl⟩
            refine ⟨⟨⟨⟨γ, hγα⟩, ⟨g, hg⟩⟩, q⟩, Set.mem_univ _, ?_⟩
            dsimp [F]
            rw [dif_pos hex]
          exact (Set.countable_univ.image F).mono hsub
        · -- nonempty
          let z : W1 := ⟨0, lt_trans hlim'.bot_lt α.2⟩
          have hz : z < α := hlim'.bot_lt
          obtain ⟨g, hg⟩ := (ih z hz).nonempty
          obtain ⟨u, hu⟩ := (ih z hz).bdd g hg
          have hex := hexists_ext z hz g hg u (u + 1) (by linarith) hu
          rw [hEq]
          exact ⟨Classical.choose hex, z, hz, g, hg, u + 1, hex, rfl⟩
        · -- zero_ge
          intro f hf
          obtain ⟨_, _, _, _, _, hgood⟩ := hgood_of_mem f hf
          exact hgood.1
        · -- strictMono
          intro f hf γ₁ γ₂ h12 h2α
          obtain ⟨_, _, _, _, _, hgood⟩ := hgood_of_mem f hf
          have h21 : γ₂.1 + 1 < α.1 := hlim'.add_one_lt h2α
          let β : W1 := ⟨γ₂.1 + 1, lt_trans h21 α.2⟩
          have hβα : β < α := h21
          have h2β : γ₂ < β := lt_add_one_ord γ₂.1
          have h1β : γ₁ < β := lt_trans h12 h2β
          have hmem : restrictVal f β ∈ levelFn β := hgood.2.2.1 β hβα
          have hlt := (ih β hβα).strictMono _ hmem γ₁ γ₂ h12 h2β
          rwa [restrictVal_lt h1β, restrictVal_lt h2β] at hlt
        · -- bdd
          intro f hf
          obtain ⟨_, _, _, _, _, hgood⟩ := hgood_of_mem f hf
          obtain ⟨v, _, hv⟩ := hgood.2.2.2
          exact ⟨v, hv⟩
        · -- downward
          intro f hf β hβα
          obtain ⟨_, _, _, _, _, hgood⟩ := hgood_of_mem f hf
          exact hgood.2.2.1 β hβα
        · -- dense
          intro γ hγα g hg u q huq hgu
          have hex := hexists_ext γ hγα g hg u q huq hgu
          have hspec := Classical.choose_spec hex
          refine ⟨Classical.choose hex, ?_, hspec.2.1, hspec.2.2.2⟩
          rw [hEq]
          exact ⟨γ, hγα, g, hg, q, hex, rfl⟩

private theorem main_proof : ∃ T : Set Node, IsAronszajnTree T := by
  let T : Set Node := {t : Node | t.val ∈ levelFn t.height}
  refine ⟨T, ?_, ?_, ?_⟩
  · -- downward closed
    intro s t ht hle
    rcases lt_or_eq_of_le hle.1 with hlt | heq
    · have hrestr : restrictVal t.val s.height = s.val := by
        funext β
        by_cases hβ : β < s.height
        · rw [restrictVal_lt hβ, hle.2 β hβ]
        · rw [restrictVal_ge (le_of_not_gt hβ), s.zero_of_ge β (le_of_not_gt hβ)]
      show s.val ∈ levelFn s.height
      rw [← hrestr]
      exact (levelProps_all t.height).downward t.val ht s.height hlt
    · have hst : s = t := by
        apply node_ext heq
        funext β
        by_cases hβ : β < s.height
        · exact hle.2 β hβ
        · rw [s.zero_of_ge β (le_of_not_gt hβ), t.zero_of_ge β (heq ▸ le_of_not_gt hβ)]
      rwa [hst]
  · -- every level nonempty and countable
    intro α
    have hP := levelProps_all α
    constructor
    · obtain ⟨f, hf⟩ := hP.nonempty
      exact ⟨⟨α, f, hP.zero_ge f hf⟩, hf, rfl⟩
    · have : Countable (levelFn α) := hP.countable.to_subtype
      let φ : {t ∈ T | t.height = α} → levelFn α := fun t =>
        ⟨t.1.val, by have h1 : t.1.val ∈ levelFn t.1.height := t.2.1; rw [t.2.2] at h1; exact h1⟩
      have hφ_inj : Function.Injective φ := by
        intro s t h
        apply Subtype.ext
        exact node_ext (s.2.2.trans t.2.2.symm) (congrArg Subtype.val h)
      exact Set.countable_coe_iff.mp hφ_inj.countable
  · -- no cofinal branch
    rintro ⟨b, hb, hchain⟩
    have hlim_w1 : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := by
      rw [← Cardinal.ord_aleph]
      exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
    have hsucc_lt : ∀ α : W1, α.1 + 1 < (ω₁ : Ordinal.{0}) := fun α =>
      hlim_w1.add_one_lt α.2
    let succW : W1 → W1 := fun α => ⟨α.1 + 1, hsucc_lt α⟩
    let g : W1 → ℚ := fun α => (b (succW α)).val α
    have hg_strict : StrictMono g := by
      intro α β hαβ
      have hβ_lt_sb : β < succW β := lt_add_one_ord β.1
      have hle_s : succW α ≤ succW β := by
        show α.1 + 1 ≤ β.1 + 1
        rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
        exact Order.succ_le_succ hαβ.le
      have hagree : (b (succW α)).val α = (b (succW β)).val α := by
        have hle := hchain (succW α) (succW β) hle_s
        have hlt_h : α < (b (succW α)).height := by
          rw [(hb (succW α)).2]
          exact lt_add_one_ord α.1
        exact hle.2 α hlt_h
      dsimp [g]
      rw [hagree]
      have hmem : (b (succW β)).val ∈ levelFn (succW β) := by
        have h1 : (b (succW β)).val ∈ levelFn (b (succW β)).height := (hb (succW β)).1
        rw [(hb (succW β)).2] at h1
        exact h1
      exact (levelProps_all (succW β)).strictMono _ hmem α β hαβ hβ_lt_sb
    have hc : Countable W1 := hg_strict.injective.countable
    exact not_countable_W1 hc

end MO255435Proof

theorem OMA.solution : type_of% @OMA.S_mo_255435.main := MO255435Proof.main_proof
