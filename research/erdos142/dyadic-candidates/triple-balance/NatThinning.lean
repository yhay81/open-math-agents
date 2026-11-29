import BlockMask
import TripleCells

namespace Erdos142AffineThinning

open Finset Erdos142TripleCells

def midPairs (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter (fun e => e.1 < e.2 ∧ 2*e.2-e.1 ∈ X)

theorem mem_midPairs {X : Finset ℕ} {a b : ℕ} :
    (a,b) ∈ midPairs X ↔ a ∈ X ∧ b ∈ X ∧ a < b ∧ 2*b-a ∈ X := by
  simp [midPairs,and_assoc]

theorem midPairs_card (X : Finset ℕ) : (midPairs X).card = (triples X).card := by
  let F := fun e : ℕ × ℕ => (e.1,e.2,2*e.2-e.1)
  have inj : Function.Injective F := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change (a,b,2*b-a) = (c,d,2*d-c) at he
    simpa only [Prod.mk.injEq] using (show a=c ∧ b=d from ⟨(Prod.mk.inj he).1,(Prod.mk.inj (Prod.mk.inj he).2).1⟩)
  have eq : (midPairs X).image F = triples X := by
    ext ⟨a,b,c⟩
    constructor
    · intro h
      obtain ⟨⟨i,j⟩,hm,he⟩ := Finset.mem_image.mp h
      change (i,j,2*j-i)=(a,b,c) at he
      cases he
      obtain ⟨ha,hb,hab,hc⟩ := mem_midPairs.mp hm
      exact mem_triples.mpr ⟨ha,hb,hc,hab,by omega⟩
    · intro h
      obtain ⟨ha,hb,hc,hab,hm⟩ := mem_triples.mp h
      have hlast : 2*b-a=c := by omega
      exact Finset.mem_image.mpr ⟨(a,b),mem_midPairs.mpr ⟨ha,hb,hab,hlast ▸ hc⟩,
        by simp [F,hlast]⟩
  rw [← eq,Finset.card_image_of_injective _ inj]

theorem midPairs_filter {X Y : Finset ℕ} (hs : Y ⊆ X) :
    ((midPairs X).filter (fun e => e.1 ∈ Y ∧ e.2 ∈ Y ∧ 2*e.2-e.1 ∈ Y)) = midPairs Y := by
  ext ⟨a,b⟩
  simp only [Finset.mem_filter,mem_midPairs]
  constructor
  · rintro ⟨⟨_,_,hab,_⟩,ha,hb,hc⟩
    exact ⟨ha,hb,hab,hc⟩
  · rintro ⟨ha,hb,hab,hc⟩
    exact ⟨⟨hs ha,hs hb,hab,hs hc⟩,ha,hb,hc⟩

/-- One affine filter, with integer parameters and both the size and triple count
in the ordinary interval. Upper bounds on the original triple count are unnecessary. -/
theorem poor_at_prime {p R h : ℕ} [Fact p.Prime] {X B : Finset ℕ}
    (posh : 0<h) (posx : 0<X.card) (sites : ∀ x∈X, x<p)
    (small : B ⊆ range R) (free : freeLabels B)
    (fit : 4*(h*R)≤p) (fill : p≤8*(h*R)) :
    ∃ Y ⊆ X, B.card*X.card ≤ 16*R*Y.card ∧
      2*R*(triples Y).card ≤ X.card * Y.card := by
  classical
  let U := blockMask p (2*h) h B
  have uc : U.card = B.card*h := mask_card B small (by omega) (by nlinarith only [fit])
  have ug : cyclicTriples U ≤ B.card*h*h :=
    mask_triples B small (by omega) (by nlinarith only [fit])
      (fun a ha b hb c hc eq => (free a ha b hb c hc eq).1)
  have edges : (midPairs X).card ≤ X.card * X.card := by
    simpa only [midPairs,Finset.card_product] using Finset.card_le_card (Finset.filter_subset
      (fun e : ℕ × ℕ => e.1 < e.2 ∧ 2*e.2-e.1 ∈ X) (X ×ˢ X))
  have ends (e : ℕ × ℕ) (he : e∈midPairs X) :
      e.1∈X ∧ e.2∈X ∧ 2*e.2-e.1∈X :=
    ⟨(mem_midPairs.mp he).1,(mem_midPairs.mp he).2.1,(mem_midPairs.mp he).2.2.2⟩
  have embed (e : ℕ × ℕ) (he : e∈midPairs X) :
      (e.1:ZMod p) ≠ (e.2:ZMod p) ∧
      ((2*e.2-e.1:ℕ):ZMod p)=2*(e.2:ZMod p)-(e.1:ZMod p) := by
    obtain ⟨ha,hb,hab,_⟩ := mem_midPairs.mp he
    constructor
    · intro hh
      have vals := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (sites _ ha),ZMod.val_natCast_of_lt (sites _ hb)] at vals
      omega
    · rw [Nat.cast_sub (by omega : e.1 ≤ 2*e.2)]
      push_cast
      rfl
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (0:ℝ)<h := by exact_mod_cast posh
  have xx : (0:ℝ)<X.card := by exact_mod_cast posx
  have bound := Nat.mul_le_mul edges ug
  have boundR : ((midPairs X).card:ℝ) * cyclicTriples U ≤
      (X.card:ℝ)*X.card*(B.card*h*h) := by exact_mod_cast bound
  have margin : (Fintype.card (ZMod p):ℝ)^2 * (B.card*h*X.card/(2*p):ℝ) ≤
      Fintype.card (ZMod p)*(U.card:ℝ)*X.card -
        ((p:ℝ)/(2*h*X.card))*(midPairs X).card*cyclicTriples U := by
    rw [ZMod.card,uc,Nat.cast_mul]
    field_simp
    nlinarith only [boundR]
  obtain ⟨Y,hs,hy⟩ := affine_thin X (midPairs X) (fun e => 2*e.2-e.1)
    (fun a => (a:ZMod p)) U ends embed _ _ margin
  rw [midPairs_filter hs,midPairs_card] at hy
  field_simp at hy
  have hx : B.card*h*h*X.card*X.card + p*p*(triples Y).card ≤
      2*h*X.card*p*Y.card := by exact_mod_cast (by nlinarith only [hy] :
        (B.card:ℝ)*h*h*X.card*X.card + p*p*(triples Y).card ≤
          2*h*X.card*p*Y.card)
  have size : B.card*h*X.card ≤ 2*p*Y.card := by
    apply Nat.le_of_mul_le_mul_right (c:=h*X.card)
    · nlinarith only [hx,Nat.zero_le (p*p*(triples Y).card)]
    · positivity
  have count : p*(triples Y).card ≤ 2*h*X.card*Y.card := by
    apply Nat.le_of_mul_le_mul_right (c:=p)
    · nlinarith only [hx,Nat.zero_le (B.card*h*h*X.card*X.card)]
    · exact (Fact.out : p.Prime).pos
  refine ⟨Y,hs,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right (c:=h) _ posh
    nlinarith only [size,Nat.mul_le_mul_right (2*Y.card) fill]
  · apply Nat.le_of_mul_le_mul_right (c:=2*h) _ (by omega)
    nlinarith only [count,Nat.mul_le_mul_right (triples Y).card fit]

end Erdos142AffineThinning
#print axioms Erdos142AffineThinning.poor_at_prime
