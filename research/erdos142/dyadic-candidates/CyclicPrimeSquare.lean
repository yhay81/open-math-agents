import PlaneBlocking
import RadixDensity

/-! Exact cyclic extremal number at the square of the progression length,
when that length is prime. The two base-p digits identify every affine line
of the finite plane with one modular p-term progression. -/
namespace Erdos142CyclicPrimeSquare
open Erdos142PlaneBlocking Erdos142FiberCRT Erdos142DigitPower Finset
variable {p : ℕ} [Fact p.Prime]
abbrev C (p : ℕ) := ZMod (p^2)

noncomputable def enc (x y : F p) : C p := ((x.val+p*y.val : ℕ):C p)

lemma enc_bound (x y : F p) : x.val+p*y.val<p^2 := by
  have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt y.val_lt)
  rw [Nat.mul_succ] at h
  rw [pow_two]
  have hx := x.val_lt
  omega

noncomputable def digits : Plane p ≃ C p where
  toFun z := enc z.1 z.2
  invFun n := ((n.val:F p),(((n.val/p:ℕ)):F p))
  left_inv := by
    rintro ⟨x,y⟩
    simp only [enc,ZMod.val_natCast_of_lt (enc_bound ..)]
    have eq : ((x.val+p*y.val:ℕ):F p)=x := by simp [F]
    rw [eq,Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,Nat.div_eq_of_lt x.val_lt,
      zero_add,ZMod.natCast_zmod_val]
  right_inv := by
    intro n
    have h : n.val/p < p := (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by
      simpa [pow_two] using n.val_lt)
    simp only [enc,ZMod.val_natCast,ZMod.val_natCast_of_lt h,Nat.mod_add_div,ZMod.natCast_zmod_val]

lemma high_cast (n : ℕ) : ((p*((n:F p).val):ℕ):C p) = ((p*n:ℕ):C p) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  simpa [F,C,pow_two,ZMod.val_natCast] using
    (Nat.mod_modEq n p).mul_left' p

lemma slant (m c : F p) {i : ℕ} (hi : i<p) :
    enc (i:F p) (c+m*i) = ((p*c.val:ℕ):C p)+(i:C p)*((1+p*m.val:ℕ):C p) := by
  have he : c+m*i = ((c.val+m.val*i:ℕ):F p) := by simp
  rw [he,enc,ZMod.val_natCast_of_lt hi,Nat.cast_add,high_cast]
  push_cast
  ring

lemma vertical (x : F p) {i : ℕ} (hi : i<p) :
    enc x (i:F p) = (x.val:C p)+(i:C p)*(p:C p) := by
  simp only [enc,ZMod.val_natCast_of_lt hi,Nat.cast_add,Nat.cast_mul,mul_comm]

lemma lines {A : Finset (C p)} (ha : free p A) :
    (∀ x : F p,∃ y : F p, enc x y∉A) ∧
    (∀ m c : F p, ∃ x : F p, enc x (c+m*x)∉A) := by
  have hp := (Fact.out : p.Prime).one_lt
  constructor
  · intro x
    by_contra! H
    have bad := ha (x.val:C p) (p:C p) (fun i hi => by simpa only [vertical x hi] using H (i:F p))
    have hpp : p<p^2 := by nlinarith
    have e := congrArg ZMod.val bad
    rw [ZMod.val_natCast_of_lt hpp,ZMod.val_zero] at e
    omega
  · intro m c
    by_contra! H
    let d := 1+p*m.val
    have bad := ha ((p*c.val:ℕ):C p) (d:C p) (fun i hi => by simpa only [slant m c hi,d] using H (i:F p))
    have bound : d<p^2 := by
      have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt m.val_lt)
      rw [Nat.mul_succ] at h
      dsimp [d]
      rw [pow_two]
      omega
    have e := congrArg ZMod.val bad
    rw [ZMod.val_natCast_of_lt bound,ZMod.val_zero] at e
    dsimp [d] at e
    omega

theorem upper {A : Finset (C p)} (ha : free p A) : A.card≤(p-1)^2 := by
  classical
  let B := Aᶜ.map (digits (p:=p)).symm.toEmbedding
  have coord (x y : F p) : (x,y)∈B ↔ enc x y∉A := by simp [B,digits]
  obtain ⟨verticalHit,slantHit⟩ := lines ha
  obtain ⟨y,hy⟩ := verticalHit 0
  let b₀ : Plane p := (0,y)
  have hit (u v : F p) (h : u≠0 ∨ v≠0) :
      ∃ b∈B,(b.1-b₀.1)*u+(b.2-b₀.2)*v=1 := by
    by_cases hv : v=0
    · have hu : u≠0 := h.resolve_right (not_ne_iff.mpr hv)
      obtain ⟨z,hz⟩ := verticalHit (1/u)
      exact ⟨(1/u,z),(coord ..).mpr hz,by simp [b₀,hv,hu]⟩
    · obtain ⟨x,hx⟩ := slantHit (-u/v) (y+1/v)
      exact ⟨(x,y+1/v+(-u/v)*x),(coord ..).mpr hx,by dsimp [b₀]; field_simp; ring⟩
  have hB := blocking B b₀ ((coord ..).mpr hy) hit
  have card : B.card+A.card=p^2 := by simp [B,card_compl_add_card,C,ZMod.card]
  have hp := (Fact.out : p.Prime).pos
  have eq : p-1+1=p := Nat.sub_add_cancel hp
  have calcSq : (p-1)^2+2*(p-1)+1=p^2 := by calc
    _ = (p-1+1)^2 := by ring
    _ = _ := by rw [eq]
  omega

theorem exact_size (p : ℕ) [Fact p.Prime] :
    (∃ A : Finset (C p), free p A ∧ A.card=(p-1)^2) ∧
    (∀ A : Finset (C p), free p A → A.card≤(p-1)^2) := by
  let D := (univ : Finset (F p)).erase 0
  refine ⟨⟨powerAlphabet D 2,power_free (Erdos142RadixDensity.digit_free (le_refl p)) 2,?_⟩,
    fun _ h => upper h⟩
  rw [power_card]
  simp [D,F,ZMod.card]

end Erdos142CyclicPrimeSquare
#print axioms Erdos142CyclicPrimeSquare.exact_size
