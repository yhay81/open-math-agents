import CyclicColumnTranslation
import Mathlib

/-! The converse direction of the extremizer classification. One omitted
low digit and one omitted point in each other fiber block every progression. -/
namespace Erdos142CyclicColumnStructure
open Erdos142PlaneBlocking Erdos142CyclicPrimeSquare Erdos142CyclicColumnTranslation Erdos142FiberCRT Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def low : C p →+* F p :=
  ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) _

lemma low_enc (x y : F p) : low (enc x y) = x := by
  rw [enc,map_natCast,Nat.cast_add,Nat.cast_mul]
  simp [F]

lemma cast_line (x y v : F p) (i : ℕ) :
    enc x (y+v*i) = enc x y +(i:C p)*((p*v.val:ℕ):C p) := by
  have h : y+v*i = ((y.val+v.val*i:ℕ):F p) := by simp
  rw [h,enc,Nat.cast_add,high_cast,enc]
  push_cast
  ring

theorem template_free {A : Finset (C p)} (t : F p) (f : F p → F p)
    (avoid : ∀ x y, enc x y ∈ A → x ≠ t ∧ y ≠ f x) : free p A := by
  intro a d h
  obtain ⟨⟨x,y⟩,ha⟩ := (digits (p:=p)).surjective a
  change enc x y=a at ha
  have no_low (n : C p) (hn:n∈A) : low n ≠ t := by
    obtain ⟨⟨u,v⟩,he⟩ := (digits (p:=p)).surjective n
    change enc u v=n at he
    rw [←he,low_enc]
    exact (avoid u v (he ▸ hn)).1
  have zero : low d = 0 := by
    by_contra hne
    let z : F p := (t-low a)/(low d)
    have hi := no_low _ (h z.val z.val_lt)
    apply hi
    rw [map_add,map_mul,map_natCast,ZMod.natCast_zmod_val]
    dsimp [z]; field_simp; ring
  obtain ⟨⟨u,v⟩,hd⟩ := (digits (p:=p)).surjective d
  change enc u v=d at hd
  have hu : u=0 := by rwa [←hd,low_enc] at zero
  subst u
  have hd' : ((p*v.val:ℕ):C p)=d := by simpa [enc] using hd
  by_cases hv : v=0
  · simpa [hv] using hd'.symm
  · let z : F p := (f x-y)/v
    have hi := h z.val z.val_lt
    rw [←ha,←hd',←cast_line] at hi
    have eq : y + v*(z.val:F p)=f x := by
      rw [ZMod.natCast_zmod_val]
      dsimp [z]; field_simp; ring
    exact ((avoid x _ hi).2 eq).elim

/-- Recover a template from the one-or-full conclusion of the polynomial lemma. -/
theorem extract (B : Finset (Plane p)) (hc:B.card=2*p-1)
    (hd : ∀ x:F p, (B.filter (fun b=>b.1=x)).card=1 ∨ (B.filter (fun b=>b.1=x)).card=p) :
    ∃ t : F p, ∃ f : F p → F p, ∀ x y, (x,y)∈B ↔ x=t ∨ y=f x := by
  classical
  let V (x : F p) := univ.filter (fun y:F p => (x,y)∈B)
  have eq (x : F p) : (V x).card = (B.filter (fun b=>b.1=x)).card := by
    apply card_bij (fun y _ => (x,y))
    · intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩
    · intro i hi j hj he
      exact congrArg Prod.snd he
    · rintro ⟨u,v⟩ h
      obtain ⟨hm,rfl⟩ := mem_filter.mp h
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩
  have sum : (∑ x:F p,(V x).card)=B.card := by
    simp_rw [eq]
    simpa using (card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=B) (t:=univ) (by simp)).symm
  have hfull : ∃ t : F p, (V t).card=p := by
    by_contra! hn
    have all (x:F p) : (V x).card=1 := (eq x).trans ((hd x).resolve_right (by simpa [←eq] using hn x))
    simp_rw [all] at sum
    simp [F,ZMod.card] at sum
    have hp := (Fact.out : p.Prime).one_lt
    omega
  obtain ⟨t,ht⟩ := hfull
  have one (x:F p) (hx:x≠t) : (V x).card=1 := by
    rcases hd x with h | h
    · exact (eq x).trans h
    · have big := sum_le_sum_of_subset (s:={x,t}) (t:=univ) (fun _ _=>mem_univ _)
          (f:=fun a:F p=>(V a).card)
      rw [sum_insert (by simpa using hx),sum_singleton,ht,eq x,h,sum] at big
      have hp := (Fact.out : p.Prime).pos
      omega
  let f (x:F p) := if hx : x=t then 0 else Classical.choose (card_eq_one.mp (one x hx))
  have hmem (x:F p) (hx:x≠t) (y:F p) : (x,y)∈B ↔ y=f x := by
    have H := Classical.choose_spec (card_eq_one.mp (one x hx))
    have e : (x,y)∈B ↔ y∈V x := by simp [V]
    rw [e,H,mem_singleton]
    simp [f,hx]
  have full : V t=univ := eq_of_subset_of_card_le (subset_univ _) (by simpa [F,ZMod.card] using ht.ge)
  refine ⟨t,f,?_⟩
  intro x y
  by_cases hx:x=t
  · subst x
    have mem : y∈V t := by rw [full]; exact mem_univ _
    simp [(mem_filter.mp mem).2]
  · simp [hx,hmem x hx y]

end Erdos142CyclicColumnStructure
#print axioms Erdos142CyclicColumnStructure.template_free
#print axioms Erdos142CyclicColumnStructure.extract
