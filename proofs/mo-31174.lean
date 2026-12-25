import OMAStatements.S_mo_31174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_31174.main := by
  classical
  constructor
  · intro hcnt
    let mkOp : Set ℕ → ℕ → ℕ → ℕ := fun S a b => if a = b ∧ a ∈ S ∧ a ≠ 0 then a else 0
    have hmem : ∀ S : Set ℕ, mkOp S ∈ {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} := by
      intro S a b c
      show mkOp S (mkOp S a b) c = mkOp S a (mkOp S b c)
      dsimp only [mkOp]
      by_cases hab : a = b ∧ a ∈ S ∧ a ≠ 0
      · rcases hab with ⟨rfl, haS, ha0⟩
        by_cases hc : a = c
        · subst hc; simp [haS, ha0]
        · simp [haS, ha0, hc]
      · by_cases hbc : b = c ∧ b ∈ S ∧ b ≠ 0
        · rcases hbc with ⟨rfl, hbS, hb0⟩
          have hne : a ≠ b := fun heq => hab ⟨heq, heq ▸ hbS, heq ▸ hb0⟩
          simp [hbS, hb0, hne]
        · simp [hab, hbc]; rintro rfl _ h0; exact absurd rfl h0
    have hinj : Function.Injective (fun S : Set {n : ℕ // n ≠ 0} =>
        mkOp (Subtype.val '' S)) := by
      intro S T heq
      ext ⟨n, hn⟩
      have h := congr_arg (fun op => op n n) heq
      dsimp only [mkOp] at h
      by_cases hS : (⟨n, hn⟩ : {n : ℕ // n ≠ 0}) ∈ S
      · have h1 : n ∈ Subtype.val '' S := ⟨⟨n, hn⟩, hS, rfl⟩
        by_cases hT : (⟨n, hn⟩ : {n : ℕ // n ≠ 0}) ∈ T
        · exact ⟨fun _ => hT, fun _ => hS⟩
        · have h2 : n ∉ Subtype.val '' T := by rintro ⟨⟨m, hm⟩, hmT, rfl⟩; exact hT hmT
          simp [h1, h2, hn] at h
      · have h1 : n ∉ Subtype.val '' S := by rintro ⟨⟨m, hm⟩, hmS, rfl⟩; exact hS hmS
        by_cases hT : (⟨n, hn⟩ : {n : ℕ // n ≠ 0}) ∈ T
        · have h2 : n ∈ Subtype.val '' T := ⟨⟨n, hn⟩, hT, rfl⟩
          simp [h1, h2, hn] at h; exact absurd h.symm hn
        · exact ⟨fun h' => absurd h' hS, fun h' => absurd h' hT⟩
    have hsub : Set.Countable (Set.range (fun S : Set {n : ℕ // n ≠ 0} => mkOp (Subtype.val '' S))) :=
      hcnt.mono (by rintro _ ⟨S, rfl⟩; exact hmem _)
    have hcard_sub : Countable (Set.range (fun S : Set {n : ℕ // n ≠ 0} => mkOp (Subtype.val '' S))) :=
      hsub.to_subtype
    have hset : Countable (Set {n : ℕ // n ≠ 0}) := by
      letI : Countable (Set.range (fun S : Set {n : ℕ // n ≠ 0} => mkOp (Subtype.val '' S))) := hcard_sub
      exact Function.Injective.countable
        (f := fun S : Set {n : ℕ // n ≠ 0} => (⟨mkOp (Subtype.val '' S), ⟨S, rfl⟩⟩ :
          Set.range (fun S : Set {n : ℕ // n ≠ 0} => mkOp (Subtype.val '' S))))
        (fun S T h => hinj (congr_arg Subtype.val h))
    have hnat : Countable (Set ℕ) := by
      letI : Countable (Set {n : ℕ // n ≠ 0}) := hset
      exact Function.Injective.countable
        (f := fun S : Set ℕ => ({x : {n : ℕ // n ≠ 0} | x.1 - 1 ∈ S} : Set {n : ℕ // n ≠ 0}))
        (fun S T h => by
          ext n
          have := congr_arg (fun U : Set {n : ℕ // n ≠ 0} => (⟨n + 1, Nat.succ_ne_zero n⟩ : {n : ℕ // n ≠ 0}) ∈ U) h
          simpa using this)
    have hnc : ¬ Countable (Set ℕ) := fun hc => by
      obtain ⟨f, hf⟩ := @exists_surjective_nat (Set ℕ) inferInstance hc
      exact Function.cantor_surjective f hf
    exact hnc hnat
  · intro hcnt
    let mkOp : Set ℕ+ → ℕ+ → ℕ+ → ℕ+ := fun S a b => if a = b ∧ a ∈ S ∧ a ≠ 1 then a else 1
    have hmem : ∀ S : Set ℕ+, mkOp S ∈ {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} := by
      intro S a b c
      show mkOp S (mkOp S a b) c = mkOp S a (mkOp S b c)
      dsimp only [mkOp]
      by_cases hab : a = b ∧ a ∈ S ∧ a ≠ 1
      · rcases hab with ⟨rfl, haS, ha1⟩
        by_cases hc : a = c
        · subst hc; simp [haS, ha1]
        · simp [haS, ha1, hc]
      · by_cases hbc : b = c ∧ b ∈ S ∧ b ≠ 1
        · rcases hbc with ⟨rfl, hbS, hb1⟩
          have hne : a ≠ b := fun heq => hab ⟨heq, heq ▸ hbS, heq ▸ hb1⟩
          simp [hbS, hb1, hne]
        · simp [hab, hbc]; rintro rfl _ h0; exact absurd rfl h0
    have hinj : Function.Injective (fun S : Set {n : ℕ+ // n ≠ 1} =>
        mkOp (Subtype.val '' S)) := by
      intro S T heq
      ext ⟨n, hn⟩
      have h := congr_arg (fun op => op n n) heq
      dsimp only [mkOp] at h
      by_cases hS : (⟨n, hn⟩ : {n : ℕ+ // n ≠ 1}) ∈ S
      · have h1 : n ∈ Subtype.val '' S := ⟨⟨n, hn⟩, hS, rfl⟩
        by_cases hT : (⟨n, hn⟩ : {n : ℕ+ // n ≠ 1}) ∈ T
        · exact ⟨fun _ => hT, fun _ => hS⟩
        · have h2 : n ∉ Subtype.val '' T := by rintro ⟨⟨m, hm⟩, hmT, rfl⟩; exact hT hmT
          simp [h1, h2, hn] at h
      · have h1 : n ∉ Subtype.val '' S := by rintro ⟨⟨m, hm⟩, hmS, rfl⟩; exact hS hmS
        by_cases hT : (⟨n, hn⟩ : {n : ℕ+ // n ≠ 1}) ∈ T
        · have h2 : n ∈ Subtype.val '' T := ⟨⟨n, hn⟩, hT, rfl⟩
          simp [h1, h2, hn] at h; exact absurd h.symm hn
        · exact ⟨fun h' => absurd h' hS, fun h' => absurd h' hT⟩
    have hsub : Set.Countable (Set.range (fun S : Set {n : ℕ+ // n ≠ 1} => mkOp (Subtype.val '' S))) :=
      hcnt.mono (by rintro _ ⟨S, rfl⟩; exact hmem _)
    have hcard_sub : Countable (Set.range (fun S : Set {n : ℕ+ // n ≠ 1} => mkOp (Subtype.val '' S))) :=
      hsub.to_subtype
    have hset : Countable (Set {n : ℕ+ // n ≠ 1}) := by
      letI : Countable (Set.range (fun S : Set {n : ℕ+ // n ≠ 1} => mkOp (Subtype.val '' S))) := hcard_sub
      exact Function.Injective.countable
        (f := fun S : Set {n : ℕ+ // n ≠ 1} => (⟨mkOp (Subtype.val '' S), ⟨S, rfl⟩⟩ :
          Set.range (fun S : Set {n : ℕ+ // n ≠ 1} => mkOp (Subtype.val '' S))))
        (fun S T h => hinj (congr_arg Subtype.val h))
    have hnat : Countable (Set ℕ) := by
      letI : Countable (Set {n : ℕ+ // n ≠ 1}) := hset
      exact Function.Injective.countable
        (f := fun S : Set ℕ => ({x : {n : ℕ+ // n ≠ 1} | x.1.val - 2 ∈ S} : Set {n : ℕ+ // n ≠ 1}))
        (fun S T h => by
          ext n
          have hn1 : (⟨n + 2, Nat.succ_pos _⟩ : ℕ+) ≠ 1 := fun heq => by
            have := congr_arg PNat.val heq; change n + 2 = 1 at this; omega
          have := congr_arg (fun U : Set {n : ℕ+ // n ≠ 1} => (⟨⟨n + 2, Nat.succ_pos _⟩, hn1⟩ : {n : ℕ+ // n ≠ 1}) ∈ U) h
          simpa using this)
    have hnc : ¬ Countable (Set ℕ) := fun hc => by
      obtain ⟨f, hf⟩ := @exists_surjective_nat (Set ℕ) inferInstance hc
      exact Function.cantor_surjective f hf
    exact hnc hnat
