import OMAStatements.S_mo_246955
import Mathlib

open OMA.S_mo_246955

namespace OMA_Helpers

private abbrev QPoset (P : Type) := P × OrderDual ℕ

private lemma preimage_isRegularOpen {P : Type} [PartialOrder P]
    {U : Set P} (hU : IsRegularOpen U) :
    IsRegularOpen (Prod.fst ⁻¹' U : Set (QPoset P)) := by
  refine ⟨fun p hp q hqp => hU.1 p.1 hp q.1 hqp.1, fun p hdense => ?_⟩
  refine hU.2 p.1 fun q hqp => ?_
  have hle : (⟨q, p.2⟩ : QPoset P) ≤ p := ⟨hqp, le_rfl⟩
  obtain ⟨r, hrq, hrU⟩ := hdense ⟨q, p.2⟩ hle
  exact ⟨r.1, hrq.1, hrU⟩

private lemma vertical_invariant {P : Type} [PartialOrder P]
    {V : Set (QPoset P)} (hV : IsRegularOpen V) (p : P) (n m : OrderDual ℕ)
    (hmem : (p, n) ∈ V) : (p, m) ∈ V := by
  refine hV.2 (p, m) fun q hq => ?_
  let k : OrderDual ℕ := OrderDual.toDual (max (OrderDual.ofDual q.2) (OrderDual.ofDual n))
  have hle1 : (q.1, k) ≤ q :=
    ⟨le_rfl, show OrderDual.ofDual q.2 ≤ max (OrderDual.ofDual q.2) (OrderDual.ofDual n) from le_max_left _ _⟩
  have hle2 : (q.1, k) ≤ (p, n) :=
    ⟨hq.1, show OrderDual.ofDual n ≤ max (OrderDual.ofDual q.2) (OrderDual.ofDual n) from le_max_right _ _⟩
  exact ⟨(q.1, k), hle1, hV.1 (p, n) hmem (q.1, k) hle2⟩

private lemma proj_isRegularOpen {P : Type} [PartialOrder P]
    {V : Set (QPoset P)} (hV : IsRegularOpen V) :
    IsRegularOpen {p : P | ∀ n : OrderDual ℕ, (p, n) ∈ V} := by
  refine ⟨fun p hp q hqp n => hV.1 (p, n) (hp n) (q, n) ⟨hqp, le_rfl⟩, fun p hdense n => ?_⟩
  refine hV.2 (p, n) fun q hqp => ?_
  obtain ⟨r, hrq, hrV⟩ := hdense q.1 hqp.1
  exact ⟨(r, q.2), ⟨hrq, le_rfl⟩, hrV q.2⟩

private def roEquiv {P : Type} [PartialOrder P] :
    RegularOpens P ≃o RegularOpens (QPoset P) where
  toFun U := ⟨Prod.fst ⁻¹' U.1, preimage_isRegularOpen U.2⟩
  invFun V := ⟨{p : P | ∀ n : OrderDual ℕ, (p, n) ∈ V.1}, proj_isRegularOpen V.2⟩
  left_inv U := by
    apply Subtype.ext
    ext p
    simp
  right_inv V := by
    apply Subtype.ext
    ext ⟨p, n⟩
    constructor
    · intro h
      exact h n
    · intro h m
      exact vertical_invariant V.2 p n m h
  map_rel_iff' := by
    intro U₁ U₂
    constructor
    · intro h p hp
      exact h (show (p, OrderDual.toDual 0) ∈ Prod.fst ⁻¹' U₁.1 from hp)
    · intro h q hq
      exact h hq

private lemma not_countablyClosed_QPoset {P : Type} [PartialOrder P] (p₀ : P) :
    ¬ IsCountablyClosed (QPoset P) := by
  intro hcc
  let c : ℕ → QPoset P := fun n => (p₀, OrderDual.toDual n)
  have hdec : ∀ n : ℕ, c (n + 1) ≤ c n := fun n => ⟨le_rfl, Nat.le_succ n⟩
  obtain ⟨⟨q, m⟩, hlb⟩ := hcc c hdec
  have h := (hlb (OrderDual.ofDual m + 1)).2
  change OrderDual.ofDual m + 1 ≤ OrderDual.ofDual m at h
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_246955.main := by
  intro P _ hne
  obtain ⟨p₀⟩ := hne
  exact ⟨OMA_Helpers.QPoset P, inferInstance,
    ⟨OMA_Helpers.roEquiv⟩, OMA_Helpers.not_countablyClosed_QPoset p₀⟩
