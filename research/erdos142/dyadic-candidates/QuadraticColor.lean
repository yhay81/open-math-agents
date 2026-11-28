import Mathlib

/-! A four-color circle mask makes every progression of length at least five monochromatic. -/

namespace Erdos142QuadraticColor

/-- Integer numerators of four centers with common denominator 25. -/
def center : Fin 4 → ℤ := ![0,1,5,6]

/-- A lift of the residue lies in the open circular interval of radius 1/400
centered at the given color. The integer lift can cross the origin. -/
def near {p : ℕ} (z : ZMod p) (j : Fin 4) : Prop :=
  ∃ t : ℤ, (t : ZMod p) = z ∧ |400*t-16*(p:ℤ)*center j| < p

/-- The difference set of the centers meets its triple modulo 25 only at zero. -/
theorem palette_rigidity : ∀ j k l m : Fin 4,
    (center j-3*center k+3*center l-center m)%25=0 → j=m ∧ k=l := by decide

private theorem round {p q : ℤ} (hp : 0 < p)
    (hlo : -8*p < 16*p*q) (hhi : 16*p*q < 8*p) : q=0 := by
  rcases lt_trichotomy q 0 with h|h|h
  · have hq : q ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hq (show 0≤16*p by positivity)
    nlinarith
  · exact h
  · have hq : 1 ≤ q := by omega
    have := mul_le_mul_of_nonneg_left hq (show 0≤16*p by positivity)
    nlinarith

/-- The third difference of four torus values forces exact congruence of their
four centers because the total signed rounding error has magnitude below 8p. -/
theorem four_rigidity {p : ℕ} (hp : 0 < p) {a b c d : ZMod p} {i j k l : Fin 4}
    (ha : near a i) (hb : near b j) (hc : near c k) (hd : near d l)
    (h : a-3*b+3*c-d=0) : i=l ∧ j=k := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  obtain ⟨z,hz,ez⟩ := hc
  obtain ⟨w,hw,ew⟩ := hd
  have dvd : (p:ℤ) ∣ x-3*y+3*z-w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa only [hx,hy,hz,hw] using h
  obtain ⟨v,hv⟩ := dvd
  let P : ℤ := center i-3*center j+3*center k-center l
  let E (t : ℤ) (f : Fin 4) := 400*t-16*(p:ℤ)*center f
  have eq : E x i-3*E y j+3*E z k-E w l = 16*(p:ℤ)*(25*v-P) := by
    dsimp [E,P]
    linear_combination 400*hv
  have bounds {t : ℤ} {f : Fin 4} (hE : |E t f| < p) : -(p:ℤ) < E t f ∧ E t f < p :=
    abs_lt.mp hE
  obtain ⟨x₀,x₁⟩ := bounds ex
  obtain ⟨y₀,y₁⟩ := bounds ey
  obtain ⟨z₀,z₁⟩ := bounds ez
  obtain ⟨w₀,w₁⟩ := bounds ew
  have intp : (0:ℤ)<p := by exact_mod_cast hp
  have q := round (p:=(p:ℤ)) (q:=25*v-P) intp (by rw [←eq]; linarith) (by rw [←eq]; linarith)
  apply palette_rigidity
  change P%25=0
  omega

/-- The four input arcs are disjoint, including the arc straddling zero. -/
theorem unique_color {p : ℕ} (hp : 0<p) {z : ZMod p} {i j : Fin 4}
    (hi : near z i) (hj : near z j) : i=j :=
  (four_rigidity hp hi hj hj hj (by ring)).1

/-- The integer-lift test is exactly membership in the open radius-1/400 arc
on the real unit circle, with the canonical representative z.val/p. -/
theorem near_iff_circle {p : ℕ} [NeZero p] (z : ZMod p) (j : Fin 4) :
    near z j ↔ ∃ n : ℤ, |(z.val:ℝ)/p-(center j:ℝ)/25+n| < 1/400 := by
  have hp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have hscale (n : ℤ) : |400*((z.val:ℤ)+n*p)-16*(p:ℤ)*center j| < p ↔
      |(z.val:ℝ)/p-(center j:ℝ)/25+n| < 1/400 := by
    have cast_iff : |400*((z.val:ℤ)+n*p)-16*(p:ℤ)*center j| < p ↔
        |400*((z.val:ℝ)+(n:ℝ)*p)-16*(p:ℝ)*(center j:ℝ)| < p := by norm_cast
    rw [cast_iff]
    have eq : 400*((z.val:ℝ)+(n:ℝ)*p)-16*(p:ℝ)*(center j:ℝ) =
        (400*(p:ℝ))*((z.val:ℝ)/p-(center j:ℝ)/25+n) := by field_simp; ring
    rw [eq,abs_mul,abs_of_pos (by positivity : 0<400*(p:ℝ))]
    have fac : (400*(p:ℝ))*(1/400)=p := by ring
    simpa only [fac] using
      (mul_lt_mul_iff_right₀ (show 0<400*(p:ℝ) by positivity) :
       400*(p:ℝ)*|(z.val:ℝ)/p-(center j:ℝ)/25+n| < 400*(p:ℝ)*(1/400) ↔ _)
  constructor
  · rintro ⟨t,ht,h⟩
    have dvd : (p:ℤ) ∣ t-z.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,ht,sub_self]
    obtain ⟨n,hn⟩ := dvd
    refine ⟨n,(hscale n).mp ?_⟩
    rwa [show (z.val:ℤ)+n*p=t by linarith]
  · rintro ⟨n,hn⟩
    refine ⟨z.val+n*p,?_,(hscale n).mpr hn⟩
    simp

/-- The polynomial may have any leading coefficient and any lower-order terms. -/
def quadratic {p : ℕ} (A B C x : ZMod p) := A*x^2+B*x+C

/-- Along a progression, any assignment of valid interval colors is constant. -/
theorem colorRigidity {p k : ℕ} (hp : 0 < p) (hk : 5 ≤ k)
    (A B C a d : ZMod p) (j : ℕ → Fin 4)
    (colored : ∀ i < k, near (quadratic A B C (a+(i:ZMod p)*d)) (j i)) :
    ∀ i < k, j i=j 0 := by
  have four (i : ℕ) (hi : i+3<k) :
      j i=j (i+3) ∧ j (i+1)=j (i+2) := by
    apply four_rigidity hp (colored i (by omega)) (colored (i+1) (by omega))
      (colored (i+2) (by omega)) (colored (i+3) hi)
    simp only [quadratic,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  have e₀ := four 0 (by omega)
  have e₁ := four 1 (by omega)
  norm_num at e₀ e₁
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hsmall : i < 3
    · interval_cases i <;> grind
    · have hsub : i-3+3=i := by omega
      have eq := (four (i-3) (by omega)).1
      rw [hsub] at eq
      exact eq.symm.trans (ih (i-3) (by omega) (by omega))

/-- Restrict four progression-free sets to the four quadratic color classes.
Their union is progression-free, even when the inputs are different sets. -/
theorem colored_union_free {p k : ℕ} (hp : 0<p) (hk : 5≤k)
    (A B C : ZMod p) (S : Fin 4 → Set (ZMod p))
    (hf : ∀ j, ∀ a d : ZMod p, (∀ i < k, a+(i:ZMod p)*d ∈ S j) → d=0)
    (a d : ZMod p) (hall : ∀ i < k, ∃ j : Fin 4,
      near (quadratic A B C (a+(i:ZMod p)*d)) j ∧ a+(i:ZMod p)*d ∈ S j) : d=0 := by
  classical
  let P (i : ℕ) (j : Fin 4) := near (quadratic A B C (a+(i:ZMod p)*d)) j ∧ a+(i:ZMod p)*d ∈ S j
  let J (i : ℕ) := if h : ∃ j,P i j then h.choose else 0
  have ok (i : ℕ) (hi : i < k) : P i (J i) := by
    have h : ∃ j,P i j := hall i hi
    simpa only [J,dif_pos h] using h.choose_spec
  have co := colorRigidity hp hk A B C a d J (fun i hi => (ok i hi).1)
  apply hf (J 0) a d
  intro i hi
  rw [←co i hi]
  exact (ok i hi).2

/-- At color j keep the pullback of S j under its own affine map, taking an empty
fiber when that slope is zero. -/
noncomputable def sample {p : ℕ} [NeZero p] (A B C : ZMod p)
    (S : Fin 4 → Finset (ZMod p)) (s t : Fin 4 → ZMod p) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun x => ∃ j, near (quadratic A B C x) j ∧ s j≠0 ∧ s j*x+t j∈S j

theorem sample_free {p k : ℕ} [Fact p.Prime] (hk : 5≤k) (A B C : ZMod p)
    (S : Fin 4 → Finset (ZMod p)) (s t : Fin 4 → ZMod p)
    (hf : ∀ j, ∀ a d : ZMod p, (∀ i < k, a+(i:ZMod p)*d∈S j) → d=0) :
    ∀ a d : ZMod p, (∀ i < k, a+(i:ZMod p)*d∈sample A B C S s t) → d=0 := by
  classical
  intro a d hall
  apply colored_union_free (Fact.out : p.Prime).pos hk A B C
    (fun j => {x | s j≠0 ∧ s j*x+t j∈S j}) _ a d
  · intro i hi
    exact (Finset.mem_filter.mp (hall i hi)).2
  · intro j a d prog
    have slope := (prog 0 (by omega)).1
    have step : s j*d=0 := by
      apply hf j (s j*a+t j) (s j*d)
      intro i hi
      have h := (prog i hi).2
      convert h using 1
      ring
    exact (mul_eq_zero.mp step).resolve_left slope

end Erdos142QuadraticColor
