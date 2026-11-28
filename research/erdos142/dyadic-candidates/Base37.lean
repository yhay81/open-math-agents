import Mathlib

/-! A cyclic three-progression-free digit alphabet with many vertex-disjoint pairs at every nonzero shift. -/

namespace Erdos142Base37

open Finset

def base : Finset ℕ := {0,1,3,7,17,24,25,28,29,35}

def lowStarts (r : ℕ) : Finset ℕ :=
  (range 37).filter (fun b => b∈base ∧ (b+r)%37∈base)

theorem low_count (r : ℕ) : 2≤(lowStarts (r%37)).card := by
  have h : ∀ a : Fin 37, 2≤(lowStarts a.val).card := by decide
  exact h ⟨r%37,Nat.mod_lt _ (by decide)⟩

theorem low_free (a d : ℕ) (h : ∀ i<3, (a+i*d)%37∈base) : d%37=0 := by
  have hfin : ∀ x y : Fin 37, (∀ i : Fin 3, (x.val+i.val*y.val)%37∈base) → y.val=0 := by decide
  apply hfin ⟨a%37,Nat.mod_lt _ (by decide)⟩ ⟨d%37,Nat.mod_lt _ (by decide)⟩
  intro i
  simpa [Nat.add_mod,Nat.mul_mod] using h i.val i.isLt

def digits : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 => (range (37*37^t)).filter fun x => x%37∈base ∧ x/37∈digits t

def starts (t h : ℕ) : Finset ℕ :=
  (digits t).filter fun x => (x+h)%(37^t)∈digits t

theorem digit_lt {t x : ℕ} (hx : x∈digits t) : x<37^t := by
  cases t with
  | zero => simpa [digits] using hx
  | succ t => simpa only [pow_succ'] using mem_range.mp (mem_filter.mp hx).1

theorem mem_succ (t x : ℕ) :
    x∈digits (t+1) ↔ x<37*37^t ∧ x%37∈base ∧ x/37∈digits t := by simp [digits]

theorem mem_mod_succ (t x : ℕ) :
    x%(37*37^t)∈digits (t+1) ↔ x%37∈base ∧ (x/37)%(37^t)∈digits t := by
  rw [mem_succ,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self]
  simp [Nat.mod_lt _ (by positivity : 0<37*37^t)]

theorem digits_free (t a d : ℕ) (hall : ∀ i<3, (a+i*d)%(37^t)∈digits t) :
    d%(37^t)=0 := by
  induction t generalizing a d with
  | zero => exact Nat.mod_one _
  | succ t ih =>
    simp only [pow_succ' 37 t,mem_mod_succ] at hall
    have low := low_free a d (fun i hi => (hall i hi).1)
    obtain ⟨e,hde⟩ := Nat.dvd_of_mod_eq_zero low
    have top := ih (a/37) e (fun i hi => by
      simpa only [hde,Nat.mul_left_comm i 37 e,Nat.add_mul_div_left _ _ (by decide : 0<37)]
        using (hall i hi).2)
    exact Nat.mod_eq_zero_of_dvd (by rw [pow_succ',hde]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero top))

theorem count_starts (t h : ℕ) : 2^t ≤ (starts t h).card := by
  induction t generalizing h with
  | zero => simp [starts,digits,Nat.mod_one]
  | succ t ih =>
    let L := lowStarts (h%37)
    let K (b : ℕ) := starts t ((b+h)/37)
    have hc := low_count h
    have add_bound : (L.card)*(2^t) ≤ ∑ b∈L,(K b).card := by
      calc
        _ = ∑ _b∈L, (2^t : ℕ) := by simp
        _ ≤ _ := sum_le_sum (fun b _ => ih ((b+h)/37))
    calc
      2^(t+1) = 2*2^t := pow_succ' _ _
      _ ≤ L.card*(2^t) := Nat.mul_le_mul_right _ hc
      _ ≤ ∑ b∈L,(K b).card := add_bound
      _ = (L.sigma K).card := (card_sigma _ _).symm
      _ ≤ (starts (t+1) h).card := by
        apply card_le_card_of_injOn (fun z : (b : ℕ) × ℕ => z.1+37*z.2)
        · rintro ⟨b,u⟩ hm
          obtain ⟨hb,hu⟩ := mem_sigma.mp hm
          obtain ⟨h37,hB,hBh⟩ := mem_filter.mp hb
          obtain ⟨hU,hUh⟩ := mem_filter.mp hu
          have small := mem_range.mp h37
          have big := digit_lt hU
          change b<37 at small
          change u<37^t at big
          have htarget : (b+h)%37∈base := by simpa only [Nat.add_mod_mod] using hBh
          apply mem_filter.mpr
          constructor
          · change b+37*u∈digits (t+1)
            apply (mem_succ _ _).mpr
            exact ⟨by omega,by simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] using hB,
              by simpa only [Nat.add_mul_div_left _ _ (by decide : 0<37),Nat.div_eq_of_lt small,Nat.zero_add] using hU⟩
          · rw [pow_succ']
            apply (mem_mod_succ _ _).mpr
            change (b+37*u+h)%37∈base ∧ (b+37*u+h)/37%37^t∈digits t
            rw [show b+37*u+h=b+h+37*u by omega,Nat.add_mul_mod_self_left,
              Nat.add_mul_div_left _ _ (by decide : 0<37)]
            exact ⟨htarget,by simpa only [Nat.add_comm] using hUh⟩
        · rintro ⟨b,u⟩ hx ⟨c,v⟩ hy eq
          obtain hb := mem_range.mp (mem_filter.mp (mem_sigma.mp hx).1).1
          obtain hc' := mem_range.mp (mem_filter.mp (mem_sigma.mp hy).1).1
          change b<37 at hb
          change c<37 at hc'
          change b+37*u=c+37*v at eq
          obtain rfl : b=c := by omega
          obtain rfl : u=v := by omega
          rfl

/-- The base alphabet as a subset of its cyclic group of representatives. -/
def alphabet (t : ℕ) : Finset (ZMod (37^t)) :=
  (digits t).image fun x : ℕ => (x:ZMod (37^t))

def pairs (t : ℕ) (h : ZMod (37^t)) : Finset (ZMod (37^t)) :=
  (alphabet t).filter fun x => x+h∈alphabet t

theorem mem_alphabet {t : ℕ} (z : ZMod (37^t)) : z∈alphabet t ↔ z.val∈digits t := by
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [ZMod.val_natCast_of_lt (digit_lt hx)] using hx
  · intro hz
    exact mem_image.mpr ⟨z.val,hz,ZMod.natCast_zmod_val z⟩

theorem alphabet_free {t : ℕ} (a d : ZMod (37^t))
    (hall : ∀ i : ℕ, i<3 → a+(i:ZMod (37^t))*d∈alphabet t) : d=0 := by
  have hval := digits_free t a.val d.val (fun i hi => by
    have h := (mem_alphabet _).mp (hall i hi)
    have e : ((a.val+i*d.val : ℕ):ZMod (37^t))=a+(i:ZMod (37^t))*d := by simp
    rwa [← e,ZMod.val_natCast] at h)
  apply ZMod.val_injective (37^t)
  simpa only [ZMod.val_zero,Nat.mod_eq_of_lt d.val_lt] using hval

theorem count_pairs (t : ℕ) (h : ZMod (37^t)) : 2^t ≤ (pairs t h).card := by
  apply (count_starts t h.val).trans
  apply card_le_card_of_injOn (fun x : ℕ => (x:ZMod (37^t)))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    refine ⟨mem_image_of_mem _ h₁,(mem_alphabet _).mpr ?_⟩
    have e : ((x+h.val : ℕ):ZMod (37^t)) = (x:ZMod (37^t))+h := by simp
    rwa [← e,ZMod.val_natCast]
  · intro x hx y hy he
    have h₁ := digit_lt (mem_filter.mp hx).1
    have h₂ := digit_lt (mem_filter.mp hy).1
    simpa only [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val he

theorem no_chain {t : ℕ} {x h : ZMod (37^t)} (hh : h≠0)
    (h₁ : x∈alphabet t) (h₂ : x+h∈alphabet t) (h₃ : x+h+h∈alphabet t) : False := by
  apply hh
  apply alphabet_free x h
  intro i hi
  interval_cases i
  · simpa using h₁
  · simpa using h₂
  · simpa [two_mul,add_assoc] using h₃

/-- At nonzero shift, all admissible directed pairs already form a matching. -/
theorem disjoint_pairs {t : ℕ} {h : ZMod (37^t)} (hh : h≠0) {x y : ZMod (37^t)}
    (hx : x∈pairs t h) (hy : y∈pairs t h) (hne : x≠y) :
    Disjoint ({x,x+h}:Finset (ZMod (37^t))) {y,y+h} := by
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  apply disjoint_left.mpr
  intro z hz₁ hz₂
  simp only [mem_insert,mem_singleton] at hz₁ hz₂
  rcases hz₁ with h₁|h₁ <;> rcases hz₂ with h₂|h₂
  · exact hne (h₁.symm.trans h₂)
  · have he : x=y+h := h₁.symm.trans h₂
    exact no_chain hh hy₁ hy₂ (he ▸ hx₂)
  · have he : y=x+h := h₂.symm.trans h₁
    exact no_chain hh hx₁ hx₂ (he ▸ hy₂)
  · exact hne (add_right_cancel (h₁.symm.trans h₂))

/-- All source labels are disjoint from the entire translated set of target labels. -/
theorem disjoint_source_target {t : ℕ} {h : ZMod (37^t)} (hh : h≠0) :
    Disjoint (pairs t h) ((pairs t h).image (fun x => x+h)) := by
  apply disjoint_left.mpr
  intro z hz htarget
  obtain ⟨x,hx,rfl⟩ := mem_image.mp htarget
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  exact no_chain hh hx₁ hx₂ (mem_filter.mp hz).2

theorem matching (t : ℕ) (h : ZMod (37^t)) (hh : h≠0) :
    ∃ S : Finset (ZMod (37^t)), 2^t≤S.card ∧
      (∀ x∈S, x∈alphabet t ∧ x+h∈alphabet t) ∧
      ∀ x∈S, ∀ y∈S, x≠y → Disjoint ({x,x+h}:Finset (ZMod (37^t))) {y,y+h} :=
  ⟨pairs t h,count_pairs t h,fun _ hx => mem_filter.mp hx,fun _ hx _ hy ne => disjoint_pairs hh hx hy ne⟩

theorem digits_card (t : ℕ) : (digits t).card=10^t := by
  induction t with
  | zero => simp [digits]
  | succ t ih =>
    let D := base ×ˢ digits t
    let f (z : ℕ × ℕ) := z.1+37*z.2
    have small (b : ℕ) (hb : b∈base) : b<37 := by
      have h : ∀ x∈base, x<37 := by decide
      exact h b hb
    have surj : D.image f=digits (t+1) := by
      ext x
      constructor
      · rintro hx
        obtain ⟨⟨b,u⟩,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨hb,hu⟩ := mem_product.mp hz
        have hblt := small b hb
        have hult := digit_lt hu
        change b<37 at hblt
        change u<37^t at hult
        apply (mem_succ _ _).mpr
        change b+37*u<37*37^t ∧ (b+37*u)%37∈base ∧ (b+37*u)/37∈digits t
        exact ⟨by omega, by simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hblt] using hb,
          by simpa only [Nat.add_mul_div_left _ _ (by decide : 0<37),Nat.div_eq_of_lt hblt,Nat.zero_add] using hu⟩
      · intro hx
        obtain ⟨_,hb,hu⟩ := (mem_succ _ _).mp hx
        exact mem_image.mpr ⟨(x%37,x/37),mem_product.mpr ⟨hb,hu⟩,Nat.mod_add_div _ _⟩
    have inj : Set.InjOn f D := by
      rintro ⟨b,u⟩ hx ⟨c,v⟩ hy eq
      have hb := small b (mem_product.mp hx).1
      have hc := small c (mem_product.mp hy).1
      change b+37*u=c+37*v at eq
      obtain rfl : b=c := by omega
      obtain rfl : u=v := by omega
      rfl
    have hcard : base.card=10 := by decide
    rw [←surj,card_image_of_injOn inj,card_product,hcard,ih,pow_succ']

theorem alphabet_card (t : ℕ) : (alphabet t).card=10^t := by
  have hj : Set.InjOn (fun x : ℕ => (x:ZMod (37^t))) (digits t) := by
    intro x hx y hy he
    simpa only [ZMod.val_natCast_of_lt (digit_lt hx),ZMod.val_natCast_of_lt (digit_lt hy)]
      using congrArg ZMod.val he
  exact (card_image_of_injOn hj).trans (digits_card t)

theorem coprime_pow {p : ℕ} (hp : Nat.Coprime 37 p) (t : ℕ) : Nat.Coprime (37^t) p :=
  hp.pow_left t

end Erdos142Base37
