import OMAStatements.S_mo_289745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289745.main := by
  have hpi02_03 : ∀ (Base : (ℕ → Prop) → Prop), OMA.S_mo_289745.BaseClosed Base →
      ∀ P, OMA.S_mo_289745.IsPi02 Base P → OMA.S_mo_289745.IsPi03 Base P := by
    intro Base hB P ⟨R, hR, hP⟩
    refine ⟨fun x a b _ => R x a b, fun x a b => hB.2.2.2 (R x a) (hR x a) (fun _ => b),
      fun x => ?_⟩
    rw [hP x]
    exact forall_congr' fun a => exists_congr fun b => ⟨fun h _ => h, fun h => h 0⟩
  have hsig02_03 : ∀ (Base : (ℕ → Prop) → Prop), OMA.S_mo_289745.BaseClosed Base →
      ∀ P, OMA.S_mo_289745.IsSigma02 Base P → OMA.S_mo_289745.IsPi03 Base P := by
    intro Base _ P ⟨R, hR, hP⟩
    refine ⟨fun x _ b c => R x b c, fun x _ b => hR x b, fun x => ?_⟩
    rw [hP x]
    exact ⟨fun h _ => h, fun h => h 0⟩
  have hpi02_and : ∀ (Base : (ℕ → Prop) → Prop), OMA.S_mo_289745.BaseClosed Base →
      ∀ P Q, OMA.S_mo_289745.IsPi02 Base P → OMA.S_mo_289745.IsPi02 Base Q →
        OMA.S_mo_289745.IsPi02 Base (fun x => P x ∧ Q x) := by
    intro Base hB P Q ⟨R, hR, hP⟩ ⟨S, hS, hQ⟩
    refine ⟨fun x a b => R x a b.unpair.1 ∧ S x a b.unpair.2,
      fun x a => hB.2.1 _ _
        (hB.2.2.2 (R x a) (hR x a) (fun b => b.unpair.1))
        (hB.2.2.2 (S x a) (hS x a) (fun b => b.unpair.2)),
      fun x => ?_⟩
    dsimp only
    rw [hP x, hQ x, ← forall_and]
    refine forall_congr' fun a => ?_
    constructor
    · rintro ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
      exact ⟨Nat.pair b₁ b₂, by simpa [Nat.unpair_pair] using ⟨hb₁, hb₂⟩⟩
    · rintro ⟨b, hb₁, hb₂⟩
      exact ⟨⟨b.unpair.1, hb₁⟩, ⟨b.unpair.2, hb₂⟩⟩
  have hpi03_and : ∀ (Base : (ℕ → Prop) → Prop), OMA.S_mo_289745.BaseClosed Base →
      ∀ P Q, OMA.S_mo_289745.IsPi03 Base P → OMA.S_mo_289745.IsPi03 Base Q →
        OMA.S_mo_289745.IsPi03 Base (fun x => P x ∧ Q x) := by
    intro Base hB P Q ⟨R, hR, hP⟩ ⟨S, hS, hQ⟩
    refine ⟨fun x a b c => R x a b.unpair.1 c ∧ S x a b.unpair.2 c,
      fun x a b => hB.2.1 _ _ (hR x a b.unpair.1) (hS x a b.unpair.2),
      fun x => ?_⟩
    dsimp only
    rw [hP x, hQ x, ← forall_and]
    refine forall_congr' fun a => ?_
    constructor
    · rintro ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
      exact ⟨Nat.pair b₁ b₂, fun c => by simpa [Nat.unpair_pair] using ⟨hb₁ c, hb₂ c⟩⟩
    · rintro ⟨b, hb⟩
      exact ⟨⟨b.unpair.1, fun c => (hb c).1⟩, ⟨b.unpair.2, fun c => (hb c).2⟩⟩
  refine ⟨fun Base hB => ⟨hpi02_03 Base hB, hsig02_03 Base hB⟩,
    fun Base hB => ⟨hpi02_and Base hB, hpi03_and Base hB⟩,
    fun Base hB P Q hP hQ => hpi03_and Base hB P Q hP (hpi02_03 Base hB Q hQ),
    ?_, ?_⟩
  · intro Base hB P
    constructor
    · rintro ⟨R, hR, hP⟩
      refine ⟨fun x a b => ¬ R x a b, fun x a => hB.1 _ (hR x a), fun x => ?_⟩
      dsimp only
      rw [hP x]; push Not; rfl
    · rintro ⟨R, hR, hP⟩
      refine ⟨fun x a b => ¬ R x a b, fun x a => hB.1 _ (hR x a), fun x => ?_⟩
      have h := hP x
      dsimp only at h
      constructor
      · intro hp
        have hnn : ¬ ¬ P x := not_not.mpr hp
        rw [h] at hnn; push Not at hnn; exact hnn
      · intro h'
        by_contra hnp
        rw [h] at hnp
        obtain ⟨a, ha⟩ := hnp
        obtain ⟨b, hb⟩ := h' a
        exact hb (ha b)
  · intro C U huniv hmem
    obtain ⟨e, he⟩ := huniv (fun x => ¬ U x x) hmem
    have h := he e
    tauto
