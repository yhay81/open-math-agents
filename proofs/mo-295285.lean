import OMAStatements.S_mo_295285
import Mathlib

namespace OMA.S_mo_295285_P

open Equiv

abbrev P5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
abbrev B5 := Bool × Bool × Bool × Bool × Bool

def apP (p : P5) : Fin 5 → Fin 5
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | 4 => p.2.2.2.2

def toP5 (p : Perm (Fin 5)) : P5 := (p 0, p 1, p 2, p 3, p 4)

lemma apP_toP5 (p : Perm (Fin 5)) (i : Fin 5) : apP (toP5 p) i = p i := by
  fin_cases i <;> rfl

def bMem (s : B5) : Fin 5 → Bool
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | 3 => s.2.2.2.1
  | 4 => s.2.2.2.2

def bOr (s t : B5) : B5 :=
  (s.1 || t.1, s.2.1 || t.2.1, s.2.2.1 || t.2.2.1, s.2.2.2.1 || t.2.2.2.1, s.2.2.2.2 || t.2.2.2.2)

def bSingle : Fin 5 → B5
  | 0 => (true, false, false, false, false)
  | 1 => (false, true, false, false, false)
  | 2 => (false, false, true, false, false)
  | 3 => (false, false, false, true, false)
  | 4 => (false, false, false, false, true)

def bImg (p : P5) (s : B5) : B5 :=
  let s0 := if s.1 then bSingle p.1 else (false, false, false, false, false)
  let s1 := if s.2.1 then bSingle p.2.1 else (false, false, false, false, false)
  let s2 := if s.2.2.1 then bSingle p.2.2.1 else (false, false, false, false, false)
  let s3 := if s.2.2.2.1 then bSingle p.2.2.2.1 else (false, false, false, false, false)
  let s4 := if s.2.2.2.2 then bSingle p.2.2.2.2 else (false, false, false, false, false)
  bOr (bOr (bOr s0 s1) (bOr s2 s3)) s4

def stepB (a b : P5) (s : B5) : B5 := bOr (bOr s (bImg a s)) (bImg b s)

def reachB (a b : P5) (i : Fin 5) : B5 :=
  stepB a b (stepB a b (stepB a b (stepB a b (bSingle i))))

def bToNat (s : B5) : ℕ :=
  (if s.1 then 1 else 0) + (if s.2.1 then 2 else 0) + (if s.2.2.1 then 4 else 0) +
  (if s.2.2.2.1 then 8 else 0) + (if s.2.2.2.2 then 16 else 0)

def bToSet (s : B5) : Finset (Fin 5) := Finset.univ.filter (fun i => bMem s i = true)

lemma mem_bToSet (s : B5) (i : Fin 5) : i ∈ bToSet s ↔ bMem s i = true := by
  simp [bToSet]

lemma bToSet_bToNat (s t : B5) : bToSet s = bToSet t ↔ bToNat s = bToNat t := by
  rcases s with ⟨s0, s1, s2, s3, s4⟩
  rcases t with ⟨t0, t1, t2, t3, t4⟩
  constructor
  · intro h
    have h0 : s0 = t0 := by
      have hh := Finset.ext_iff.mp h 0; rw [mem_bToSet, mem_bToSet] at hh
      cases s0 <;> cases t0 <;> simp [bMem] at hh ⊢
    have h1 : s1 = t1 := by
      have hh := Finset.ext_iff.mp h 1; rw [mem_bToSet, mem_bToSet] at hh
      cases s1 <;> cases t1 <;> simp [bMem] at hh ⊢
    have h2 : s2 = t2 := by
      have hh := Finset.ext_iff.mp h 2; rw [mem_bToSet, mem_bToSet] at hh
      cases s2 <;> cases t2 <;> simp [bMem] at hh ⊢
    have h3 : s3 = t3 := by
      have hh := Finset.ext_iff.mp h 3; rw [mem_bToSet, mem_bToSet] at hh
      cases s3 <;> cases t3 <;> simp [bMem] at hh ⊢
    have h4 : s4 = t4 := by
      have hh := Finset.ext_iff.mp h 4; rw [mem_bToSet, mem_bToSet] at hh
      cases s4 <;> cases t4 <;> simp [bMem] at hh ⊢
    subst h0; subst h1; subst h2; subst h3; subst h4; rfl
  · intro h
    have hb0 : ∀ a b c d e : Bool, bToNat (a, b, c, d, e) % 2 = if a then 1 else 0 := by decide
    have hb1 : ∀ a b c d e : Bool, bToNat (a, b, c, d, e) / 2 % 2 = if b then 1 else 0 := by decide
    have hb2 : ∀ a b c d e : Bool, bToNat (a, b, c, d, e) / 4 % 2 = if c then 1 else 0 := by decide
    have hb3 : ∀ a b c d e : Bool, bToNat (a, b, c, d, e) / 8 % 2 = if d then 1 else 0 := by decide
    have hb4 : ∀ a b c d e : Bool, bToNat (a, b, c, d, e) / 16 % 2 = if e then 1 else 0 := by decide
    have h0 : s0 = t0 := by
      have := congrArg (· % 2) h; rw [hb0, hb0] at this; cases s0 <;> cases t0 <;> simp at this ⊢
    have h1 : s1 = t1 := by
      have := congrArg (fun x => x / 2 % 2) h; rw [hb1, hb1] at this; cases s1 <;> cases t1 <;> simp at this ⊢
    have h2 : s2 = t2 := by
      have := congrArg (fun x => x / 4 % 2) h; rw [hb2, hb2] at this; cases s2 <;> cases t2 <;> simp at this ⊢
    have h3 : s3 = t3 := by
      have := congrArg (fun x => x / 8 % 2) h; rw [hb3, hb3] at this; cases s3 <;> cases t3 <;> simp at this ⊢
    have h4 : s4 = t4 := by
      have := congrArg (fun x => x / 16 % 2) h; rw [hb4, hb4] at this; cases s4 <;> cases t4 <;> simp at this ⊢
    subst h0; subst h1; subst h2; subst h3; subst h4; rfl

lemma mem_bToSet_bOr (s t : B5) (j : Fin 5) :
    j ∈ bToSet (bOr s t) ↔ j ∈ bToSet s ∨ j ∈ bToSet t := by
  simp only [mem_bToSet]
  fin_cases j <;> simp [bMem, bOr]

lemma mem_bToSet_bSingle (i j : Fin 5) : j ∈ bToSet (bSingle i) ↔ j = i := by
  simp only [mem_bToSet]
  fin_cases i <;> fin_cases j <;> decide

lemma mem_bToSet_false (j : Fin 5) : j ∉ bToSet (false, false, false, false, false) := by
  rw [mem_bToSet]; fin_cases j <;> decide

lemma mem_bToSet_bImg (p : Perm (Fin 5)) (s : B5) (j : Fin 5) :
    j ∈ bToSet (bImg (toP5 p) s) ↔ j ∈ (bToSet s).image p := by
  simp only [Finset.mem_image]
  constructor
  · intro hj
    simp only [bImg, mem_bToSet_bOr] at hj
    rcases hj with (((h0 | h1) | (h2 | h3)) | h4)
    · by_cases hs : s.1 = true
      · rw [if_pos hs, mem_bToSet_bSingle] at h0; exact ⟨0, (mem_bToSet s 0).mpr hs, h0.symm⟩
      · rw [if_neg hs] at h0; exact absurd h0 (mem_bToSet_false j)
    · by_cases hs : s.2.1 = true
      · rw [if_pos hs, mem_bToSet_bSingle] at h1; exact ⟨1, (mem_bToSet s 1).mpr hs, h1.symm⟩
      · rw [if_neg hs] at h1; exact absurd h1 (mem_bToSet_false j)
    · by_cases hs : s.2.2.1 = true
      · rw [if_pos hs, mem_bToSet_bSingle] at h2; exact ⟨2, (mem_bToSet s 2).mpr hs, h2.symm⟩
      · rw [if_neg hs] at h2; exact absurd h2 (mem_bToSet_false j)
    · by_cases hs : s.2.2.2.1 = true
      · rw [if_pos hs, mem_bToSet_bSingle] at h3; exact ⟨3, (mem_bToSet s 3).mpr hs, h3.symm⟩
      · rw [if_neg hs] at h3; exact absurd h3 (mem_bToSet_false j)
    · by_cases hs : s.2.2.2.2 = true
      · rw [if_pos hs, mem_bToSet_bSingle] at h4; exact ⟨4, (mem_bToSet s 4).mpr hs, h4.symm⟩
      · rw [if_neg hs] at h4; exact absurd h4 (mem_bToSet_false j)
  · rintro ⟨i, hi, rfl⟩
    simp only [bImg, mem_bToSet_bOr]
    have hsi : bMem s i = true := (mem_bToSet s i).mp hi
    fin_cases i
    · left; left; left; simp [bMem] at hsi; rw [if_pos hsi, mem_bToSet_bSingle]; rfl
    · left; left; right; simp [bMem] at hsi; rw [if_pos hsi, mem_bToSet_bSingle]; rfl
    · left; right; left; simp [bMem] at hsi; rw [if_pos hsi, mem_bToSet_bSingle]; rfl
    · left; right; right; simp [bMem] at hsi; rw [if_pos hsi, mem_bToSet_bSingle]; rfl
    · right; simp [bMem] at hsi; rw [if_pos hsi, mem_bToSet_bSingle]; rfl

lemma bToSet_stepB (a b : Perm (Fin 5)) (s : B5) :
    bToSet (stepB (toP5 a) (toP5 b) s) = OMA.S_mo_295285.step a b (bToSet s) := by
  ext j
  simp only [stepB, OMA.S_mo_295285.step, mem_bToSet_bOr, Finset.mem_union, mem_bToSet_bImg]

lemma bToSet_bSingle (i : Fin 5) : bToSet (bSingle i) = {i} := by
  ext j; simp [mem_bToSet_bSingle]

lemma bToSet_reachB (a b : Perm (Fin 5)) (i : Fin 5) :
    bToSet (reachB (toP5 a) (toP5 b) i) = OMA.S_mo_295285.reach a b i := by
  unfold reachB OMA.S_mo_295285.reach
  change bToSet (stepB (toP5 a) (toP5 b) (stepB (toP5 a) (toP5 b) (stepB (toP5 a) (toP5 b) (stepB (toP5 a) (toP5 b) (bSingle i))))) =
    OMA.S_mo_295285.step a b (OMA.S_mo_295285.step a b (OMA.S_mo_295285.step a b (OMA.S_mo_295285.step a b {i})))
  rw [bToSet_stepB, bToSet_stepB, bToSet_stepB, bToSet_stepB, bToSet_bSingle]

def distinctCount (x0 x1 x2 x3 x4 : ℕ) : ℕ :=
  1 + (if x1 == x0 then 0 else 1) +
  (if x2 == x0 || x2 == x1 then 0 else 1) +
  (if x3 == x0 || x3 == x1 || x3 == x2 then 0 else 1) +
  (if x4 == x0 || x4 == x1 || x4 == x2 || x4 == x3 then 0 else 1)

lemma card_insert_ite {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (b : Prop) [Decidable b]
    (h : a ∈ s ↔ b) : (insert a s).card = s.card + if b then 0 else 1 := by
  by_cases hb : b
  · rw [if_pos hb, Finset.insert_eq_of_mem (h.mpr hb), Nat.add_zero]
  · rw [if_neg hb, Finset.card_insert_of_notMem (mt h.mp hb)]

lemma card_image_fin5 {α : Type*} [DecidableEq α] (f : Fin 5 → α) (g : Fin 5 → ℕ)
    (hiff : ∀ i j : Fin 5, f i = f j ↔ g i = g j) :
    (Finset.univ.image f).card = distinctCount (g 0) (g 1) (g 2) (g 3) (g 4) := by
  have himg : Finset.univ.image f = ({f 4, f 3, f 2, f 1, f 0} : Finset α) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  rw [himg]
  have h1 : f 1 ∈ ({f 0} : Finset α) ↔ (g 1 == g 0) = true := by
    simp only [Finset.mem_singleton, hiff, beq_iff_eq]
  have h2 : f 2 ∈ ({f 1, f 0} : Finset α) ↔ (g 2 == g 0 || g 2 == g 1) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hiff, Bool.or_eq_true, beq_iff_eq, or_comm]
  have h3 : f 3 ∈ ({f 2, f 1, f 0} : Finset α) ↔ (g 3 == g 0 || g 3 == g 1 || g 3 == g 2) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hiff, Bool.or_eq_true, beq_iff_eq]; tauto
  have h4 : f 4 ∈ ({f 3, f 2, f 1, f 0} : Finset α) ↔ (g 4 == g 0 || g 4 == g 1 || g 4 == g 2 || g 4 == g 3) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hiff, Bool.or_eq_true, beq_iff_eq]; tauto
  rw [card_insert_ite (f 4) _ _ h4, card_insert_ite (f 3) _ _ h3,
      card_insert_ite (f 2) _ _ h2, card_insert_ite (f 1) _ _ h1, Finset.card_singleton]
  simp only [distinctCount]

def numOrbitsB (a b : P5) : ℕ :=
  distinctCount (bToNat (reachB a b 0)) (bToNat (reachB a b 1)) (bToNat (reachB a b 2))
    (bToNat (reachB a b 3)) (bToNat (reachB a b 4))

lemma numOrbits_eq (a b : Perm (Fin 5)) :
    OMA.S_mo_295285.numOrbits a b = numOrbitsB (toP5 a) (toP5 b) := by
  unfold OMA.S_mo_295285.numOrbits numOrbitsB
  refine Eq.trans ?_ (card_image_fin5 (OMA.S_mo_295285.reach a b) (fun i => bToNat (reachB (toP5 a) (toP5 b) i)) ?_)
  · refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  · intro i j
    rw [← bToSet_reachB, ← bToSet_reachB, bToSet_bToNat]

def invP5 (p : P5) : P5 :=
  let f (j : Fin 5) : Fin 5 :=
    if p.1 == j then 0 else if p.2.1 == j then 1 else if p.2.2.1 == j then 2
    else if p.2.2.2.1 == j then 3 else 4
  (f 0, f 1, f 2, f 3, f 4)

def mulP5 (p q : P5) : P5 := (apP p q.1, apP p q.2.1, apP p q.2.2.1, apP p q.2.2.2.1, apP p q.2.2.2.2)

lemma toP5_mul (p q : Perm (Fin 5)) : toP5 (p * q) = mulP5 (toP5 p) (toP5 q) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact (apP_toP5 p (q 0)).symm
  · exact (apP_toP5 p (q 1)).symm
  · exact (apP_toP5 p (q 2)).symm
  · exact (apP_toP5 p (q 3)).symm
  · exact (apP_toP5 p (q 4)).symm

lemma toP5_inv (p : Perm (Fin 5)) : toP5 p⁻¹ = invP5 (toP5 p) := by
  have hi : ∀ (i j : Fin 5), p i = j → p⁻¹ j = i := fun i j he => by
    rw [← he]; exact p.symm_apply_apply i
  have h : ∀ j : Fin 5, p⁻¹ j = apP (invP5 (toP5 p)) j := by
    intro j
    have hinv_eq : apP (invP5 (toP5 p)) j =
        if p 0 == j then 0 else if p 1 == j then 1 else if p 2 == j then 2
        else if p 3 == j then 3 else 4 := by
      fin_cases j <;> rfl
    rw [hinv_eq]
    by_cases h0 : p 0 = j
    · rw [if_pos (beq_iff_eq.mpr h0)]; exact hi 0 j h0
    · rw [if_neg (mt beq_iff_eq.mp h0)]
      by_cases h1 : p 1 = j
      · rw [if_pos (beq_iff_eq.mpr h1)]; exact hi 1 j h1
      · rw [if_neg (mt beq_iff_eq.mp h1)]
        by_cases h2 : p 2 = j
        · rw [if_pos (beq_iff_eq.mpr h2)]; exact hi 2 j h2
        · rw [if_neg (mt beq_iff_eq.mp h2)]
          by_cases h3 : p 3 = j
          · rw [if_pos (beq_iff_eq.mpr h3)]; exact hi 3 j h3
          · rw [if_neg (mt beq_iff_eq.mp h3)]
            obtain ⟨k, hk⟩ := p.surjective j
            fin_cases k
            · exact absurd hk h0
            · exact absurd hk h1
            · exact absurd hk h2
            · exact absurd hk h3
            · exact hi 4 j hk
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (Prod.ext (h 3) (h 4))))

lemma toP5_inj : Function.Injective toP5 := by
  intro p q h; ext i; fin_cases i
  · exact congrArg (fun x : P5 => x.1.val) h
  · exact congrArg (fun x : P5 => x.2.1.val) h
  · exact congrArg (fun x : P5 => x.2.2.1.val) h
  · exact congrArg (fun x : P5 => x.2.2.2.1.val) h
  · exact congrArg (fun x : P5 => x.2.2.2.2.val) h

def pChunk0 : List P5 := [
  (0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4), (0, 1, 3, 4, 2), (0, 1, 4, 2, 3), (0, 1, 4, 3, 2),
  (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (0, 2, 3, 1, 4), (0, 2, 3, 4, 1), (0, 2, 4, 1, 3), (0, 2, 4, 3, 1),
  (0, 3, 1, 2, 4), (0, 3, 1, 4, 2), (0, 3, 2, 1, 4), (0, 3, 2, 4, 1), (0, 3, 4, 1, 2), (0, 3, 4, 2, 1),
  (0, 4, 1, 2, 3), (0, 4, 1, 3, 2), (0, 4, 2, 1, 3), (0, 4, 2, 3, 1), (0, 4, 3, 1, 2), (0, 4, 3, 2, 1)
]
def pChunk1 : List P5 := [
  (1, 0, 2, 3, 4), (1, 0, 2, 4, 3), (1, 0, 3, 2, 4), (1, 0, 3, 4, 2), (1, 0, 4, 2, 3), (1, 0, 4, 3, 2),
  (1, 2, 0, 3, 4), (1, 2, 0, 4, 3), (1, 2, 3, 0, 4), (1, 2, 3, 4, 0), (1, 2, 4, 0, 3), (1, 2, 4, 3, 0),
  (1, 3, 0, 2, 4), (1, 3, 0, 4, 2), (1, 3, 2, 0, 4), (1, 3, 2, 4, 0), (1, 3, 4, 0, 2), (1, 3, 4, 2, 0),
  (1, 4, 0, 2, 3), (1, 4, 0, 3, 2), (1, 4, 2, 0, 3), (1, 4, 2, 3, 0), (1, 4, 3, 0, 2), (1, 4, 3, 2, 0)
]
def pChunk2 : List P5 := [
  (2, 0, 1, 3, 4), (2, 0, 1, 4, 3), (2, 0, 3, 1, 4), (2, 0, 3, 4, 1), (2, 0, 4, 1, 3), (2, 0, 4, 3, 1),
  (2, 1, 0, 3, 4), (2, 1, 0, 4, 3), (2, 1, 3, 0, 4), (2, 1, 3, 4, 0), (2, 1, 4, 0, 3), (2, 1, 4, 3, 0),
  (2, 3, 0, 1, 4), (2, 3, 0, 4, 1), (2, 3, 1, 0, 4), (2, 3, 1, 4, 0), (2, 3, 4, 0, 1), (2, 3, 4, 1, 0),
  (2, 4, 0, 1, 3), (2, 4, 0, 3, 1), (2, 4, 1, 0, 3), (2, 4, 1, 3, 0), (2, 4, 3, 0, 1), (2, 4, 3, 1, 0)
]
def pChunk3 : List P5 := [
  (3, 0, 1, 2, 4), (3, 0, 1, 4, 2), (3, 0, 2, 1, 4), (3, 0, 2, 4, 1), (3, 0, 4, 1, 2), (3, 0, 4, 2, 1),
  (3, 1, 0, 2, 4), (3, 1, 0, 4, 2), (3, 1, 2, 0, 4), (3, 1, 2, 4, 0), (3, 1, 4, 0, 2), (3, 1, 4, 2, 0),
  (3, 2, 0, 1, 4), (3, 2, 0, 4, 1), (3, 2, 1, 0, 4), (3, 2, 1, 4, 0), (3, 2, 4, 0, 1), (3, 2, 4, 1, 0),
  (3, 4, 0, 1, 2), (3, 4, 0, 2, 1), (3, 4, 1, 0, 2), (3, 4, 1, 2, 0), (3, 4, 2, 0, 1), (3, 4, 2, 1, 0)
]
def pChunk4 : List P5 := [
  (4, 0, 1, 2, 3), (4, 0, 1, 3, 2), (4, 0, 2, 1, 3), (4, 0, 2, 3, 1), (4, 0, 3, 1, 2), (4, 0, 3, 2, 1),
  (4, 1, 0, 2, 3), (4, 1, 0, 3, 2), (4, 1, 2, 0, 3), (4, 1, 2, 3, 0), (4, 1, 3, 0, 2), (4, 1, 3, 2, 0),
  (4, 2, 0, 1, 3), (4, 2, 0, 3, 1), (4, 2, 1, 0, 3), (4, 2, 1, 3, 0), (4, 2, 3, 0, 1), (4, 2, 3, 1, 0),
  (4, 3, 0, 1, 2), (4, 3, 0, 2, 1), (4, 3, 1, 0, 2), (4, 3, 1, 2, 0), (4, 3, 2, 0, 1), (4, 3, 2, 1, 0)
]
def perms120 : List P5 := pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4

lemma perms120_len : perms120.length = 120 := rfl
lemma perms120_nodup : perms120.Nodup := by decide
def isDistinct5 (a b c d e : Fin 5) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e

lemma mem_perms120_of_distinct (a b c d e : Fin 5) :
    isDistinct5 a b c d e = true → (a, b, c, d, e) ∈ perms120 := by
  fin_cases a
  · have h : ∀ b c d e : Fin 5, isDistinct5 0 b c d e = true → (0, b, c, d, e) ∈ pChunk0 := by decide
    intro hd; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h b c d e hd))))
  · have h : ∀ b c d e : Fin 5, isDistinct5 1 b c d e = true → (1, b, c, d, e) ∈ pChunk1 := by decide
    intro hd; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (h b c d e hd))))
  · have h : ∀ b c d e : Fin 5, isDistinct5 2 b c d e = true → (2, b, c, d, e) ∈ pChunk2 := by decide
    intro hd; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (h b c d e hd)))
  · have h : ∀ b c d e : Fin 5, isDistinct5 3 b c d e = true → (3, b, c, d, e) ∈ pChunk3 := by decide
    intro hd; exact List.mem_append_left _ (List.mem_append_right _ (h b c d e hd))
  · have h : ∀ b c d e : Fin 5, isDistinct5 4 b c d e = true → (4, b, c, d, e) ∈ pChunk4 := by decide
    intro hd; exact List.mem_append_right _ (h b c d e hd)

lemma perms120_mem_of_perm (p : Perm (Fin 5)) : toP5 p ∈ perms120 := by
  apply mem_perms120_of_distinct
  simp [isDistinct5, p.injective.eq_iff]

lemma image_toP5_univ : Finset.univ.image toP5 = perms120.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩; exact List.mem_toFinset.mpr (perms120_mem_of_perm p)
  · have h1 : perms120.toFinset.card = 120 := by rw [List.toFinset_card_of_nodup perms120_nodup, perms120_len]
    rw [h1, Finset.card_image_of_injective _ toP5_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide

def countChunk (l : List P5) (π : P5) (k : ℕ) : ℕ := l.countP (fun s => numOrbitsB s (mulP5 (invP5 s) π) == k)
def countRow (π : P5) (k : ℕ) : ℕ := countChunk perms120 π k

lemma countRow_split (π : P5) (k : ℕ) :
    countRow π k = countChunk pChunk0 π k + countChunk pChunk1 π k + countChunk pChunk2 π k + countChunk pChunk3 π k + countChunk pChunk4 π k := by
  simp [countRow, countChunk, perms120, List.countP_append, Nat.add_assoc]

lemma factCount_eq_countRow (π : Perm (Fin 5)) (k : ℕ) :
    OMA.S_mo_295285.factCount π k = countRow (toP5 π) k := by
  unfold OMA.S_mo_295285.factCount countRow countChunk
  have hcard : (Finset.univ.filter fun s : Perm (Fin 5) => OMA.S_mo_295285.numOrbits s (s⁻¹ * π) = k).card =
      (perms120.toFinset.filter fun s : P5 => numOrbitsB s (mulP5 (invP5 s) (toP5 π)) = k).card := by
    refine Finset.card_bij (fun s _ => toP5 s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      refine ⟨?_, ?_⟩
      · rw [← image_toP5_univ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
      · rw [← toP5_inv, ← toP5_mul, ← numOrbits_eq]; exact hs
    · intro s₁ _ s₂ _ h; exact toP5_inj h
    · intro t ht
      have hmem : t ∈ perms120.toFinset := (Finset.mem_filter.mp ht).1
      have hpred : numOrbitsB t (mulP5 (invP5 t) (toP5 π)) = k := (Finset.mem_filter.mp ht).2
      rw [← image_toP5_univ] at hmem
      rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
      refine ⟨s, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [numOrbits_eq, toP5_mul, toP5_inv]; exact hpred
  refine hcard.trans ?_
  have hnd : (perms120.filter fun s => numOrbitsB s (mulP5 (invP5 s) (toP5 π)) == k).Nodup :=
    perms120_nodup.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq]

lemma row0 (k : Fin 5) : countRow (0, 1, 2, 3, 4) (k.val + 1) = OMA.S_mo_295285.table 0 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (0, 1, 2, 3, 4) (k.val + 1) = ![0, 6, 11, 6, 1] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (0, 1, 2, 3, 4) (k.val + 1) = ![6, 11, 6, 1, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (0, 1, 2, 3, 4) (k.val + 1) = ![6, 11, 6, 1, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (0, 1, 2, 3, 4) (k.val + 1) = ![6, 11, 6, 1, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (0, 1, 2, 3, 4) (k.val + 1) = ![6, 11, 6, 1, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide
lemma row1 (k : Fin 5) : countRow (1, 0, 2, 3, 4) (k.val + 1) = OMA.S_mo_295285.table 1 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (1, 0, 2, 3, 4) (k.val + 1) = ![6, 11, 6, 1, 0] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (1, 0, 2, 3, 4) (k.val + 1) = ![6, 11, 6, 1, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (1, 0, 2, 3, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (1, 0, 2, 3, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (1, 0, 2, 3, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide
lemma row2 (k : Fin 5) : countRow (1, 0, 3, 2, 4) (k.val + 1) = OMA.S_mo_295285.table 2 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (1, 0, 3, 2, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (1, 0, 3, 2, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (1, 0, 3, 2, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (1, 0, 3, 2, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (1, 0, 3, 2, 4) (k.val + 1) = ![20, 4, 0, 0, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide
lemma row3 (k : Fin 5) : countRow (1, 2, 0, 3, 4) (k.val + 1) = OMA.S_mo_295285.table 3 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (1, 2, 0, 3, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (1, 2, 0, 3, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (1, 2, 0, 3, 4) (k.val + 1) = ![12, 10, 2, 0, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (1, 2, 0, 3, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (1, 2, 0, 3, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide
lemma row4 (k : Fin 5) : countRow (1, 2, 0, 4, 3) (k.val + 1) = OMA.S_mo_295285.table 4 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (1, 2, 0, 4, 3) (k.val + 1) = ![20, 4, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (1, 2, 0, 4, 3) (k.val + 1) = ![20, 4, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (1, 2, 0, 4, 3) (k.val + 1) = ![20, 4, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (1, 2, 0, 4, 3) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (1, 2, 0, 4, 3) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide
lemma row5 (k : Fin 5) : countRow (1, 2, 3, 0, 4) (k.val + 1) = OMA.S_mo_295285.table 5 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (1, 2, 3, 0, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (1, 2, 3, 0, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (1, 2, 3, 0, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (1, 2, 3, 0, 4) (k.val + 1) = ![18, 6, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (1, 2, 3, 0, 4) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide
lemma row6 (k : Fin 5) : countRow (1, 2, 3, 4, 0) (k.val + 1) = OMA.S_mo_295285.table 6 k := by
  rw [countRow_split]
  have c0 : countChunk pChunk0 (1, 2, 3, 4, 0) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c1 : countChunk pChunk1 (1, 2, 3, 4, 0) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c2 : countChunk pChunk2 (1, 2, 3, 4, 0) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c3 : countChunk pChunk3 (1, 2, 3, 4, 0) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  have c4 : countChunk pChunk4 (1, 2, 3, 4, 0) (k.val + 1) = ![24, 0, 0, 0, 0] k := by
    fin_cases k <;> decide
  rw [c0, c1, c2, c3, c4]; fin_cases k <;> decide

end OMA.S_mo_295285_P

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r k
  rw [OMA.S_mo_295285_P.factCount_eq_countRow]
  fin_cases r
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 0)) (k.val + 1) = OMA.S_mo_295285.table 0 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 0) = (0, 1, 2, 3, 4) by decide]
    exact OMA.S_mo_295285_P.row0 k
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 1)) (k.val + 1) = OMA.S_mo_295285.table 1 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 1) = (1, 0, 2, 3, 4) by decide]
    exact OMA.S_mo_295285_P.row1 k
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 2)) (k.val + 1) = OMA.S_mo_295285.table 2 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 2) = (1, 0, 3, 2, 4) by decide]
    exact OMA.S_mo_295285_P.row2 k
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 3)) (k.val + 1) = OMA.S_mo_295285.table 3 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 3) = (1, 2, 0, 3, 4) by decide]
    exact OMA.S_mo_295285_P.row3 k
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 4)) (k.val + 1) = OMA.S_mo_295285.table 4 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 4) = (1, 2, 0, 4, 3) by decide]
    exact OMA.S_mo_295285_P.row4 k
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 5)) (k.val + 1) = OMA.S_mo_295285.table 5 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 5) = (1, 2, 3, 0, 4) by decide]
    exact OMA.S_mo_295285_P.row5 k
  · change OMA.S_mo_295285_P.countRow (OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 6)) (k.val + 1) = OMA.S_mo_295285.table 6 k
    rw [show OMA.S_mo_295285_P.toP5 (OMA.S_mo_295285.rep 6) = (1, 2, 3, 4, 0) by decide]
    exact OMA.S_mo_295285_P.row6 k
