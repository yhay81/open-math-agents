import CyclicPrimeSquare
import Mathlib

/-! Crossing a base-p digit boundary shears exactly one suffix of the
columns. Every one of those shears of the holes meets all slant lines. -/
namespace Erdos142CyclicColumnTranslation
open Erdos142CyclicPrimeSquare Erdos142PlaneBlocking Erdos142FiberCRT Finset
variable {p : ℕ} [Fact p.Prime]

lemma digit_line (w m j : ℕ) :
    enc (j : F p) ((w + m*j + j/p : ℕ) : F p) =
      ((j+p*(w+m*j) : ℕ) : C p) := by
  unfold enc
  rw [Nat.cast_add,high_cast,ZMod.val_natCast,←Nat.cast_add]
  congr 1
  have h := Nat.mod_add_div j p
  rw [Nat.mul_add]
  omega

lemma digit_overflow {t i : ℕ} (ht : t ≤ p) (hi : i < p) :
    (t+i)/p = if t ≤ ((t+i : ℕ):F p).val then 0 else 1 := by
  have hp := (Fact.out : p.Prime).pos
  rw [ZMod.val_natCast]
  by_cases h : t+i<p
  · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,if_pos (by omega)]
  · have hd : (t+i)/p = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hm := Nat.mod_add_div (t+i) p
    rw [hd,Nat.mul_one] at hm
    rw [hd,if_neg (by omega)]

noncomputable def holes (A : Finset (C p)) : Finset (Plane p) :=
  Aᶜ.map (digits (p:=p)).symm.toEmbedding

lemma mem_holes (A : Finset (C p)) (x y : F p) : (x,y)∈holes A ↔ enc x y∉A := by
  classical
  simp [holes,digits]

theorem translated_lines {A : Finset (C p)} (ha : free p A) (t : ℕ)
    (ht : t≤p) (m c : F p) : ∃ b∈holes A,
    b.2+(if t≤b.1.val then 1 else 0)=c+m*b.1 := by
  classical
  let w := (c-1).val
  let d := 1+p*m.val
  let a := t+p*(w+m.val*t)
  have hp := (Fact.out : p.Prime).one_lt
  have dlt : d<p^2 := by
    have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt m.val_lt)
    rw [Nat.mul_succ] at h
    dsimp [d]; rw [pow_two]; omega
  have dn : (d:C p)≠0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt dlt,ZMod.val_zero] at e
    dsimp [d] at e; omega
  have missing : ∃ i<p, (a:C p)+(i:C p)*(d:C p)∉A := by
    by_contra! h
    exact dn (ha (a:C p) (d:C p) h)
  obtain ⟨i,hi,miss⟩ := missing
  let x : F p := ((t+i:ℕ):F p)
  let y : F p := ((w+m.val*(t+i)+(t+i)/p:ℕ):F p)
  refine ⟨(x,y),(mem_holes ..).mpr ?_,?_⟩
  · have eq : enc x y=(a:C p)+(i:C p)*(d:C p) := by
      rw [show enc x y = (((t+i)+p*(w+m.val*(t+i)):ℕ):C p) from digit_line ..]
      dsimp [a,d]; push_cast; ring
    rwa [eq]
  · change y+(if t≤x.val then 1 else 0)=c+m*x
    have h := digit_overflow ht hi
    change (t+i)/p = if t≤x.val then 0 else 1 at h
    have hw : (w:F p)=c-1 := ZMod.natCast_zmod_val ..
    have hy : y=(w:F p)+m*x+(((t+i)/p:ℕ):F p) := by
      dsimp [y,x]; push_cast; simp [F]
    rw [hy,hw,h]
    split <;> simp <;> ring

end Erdos142CyclicColumnTranslation
#print axioms Erdos142CyclicColumnTranslation.translated_lines
