import Mathlib.Tactic

namespace TerminalWords

/-- One folded real angle at a fixed common height. Branch one has both upper
bounds because its right endpoint is the minimum of the two expressions. -/
structure Tap (L y : ℝ) (tag : ℤ) : Prop where
  binary : 0 ≤ tag ∧ tag ≤ 1
  lower : -4*L < y
  upper : y < 4*L
  extra : tag = 1 → 3*y < 1-20*L

private theorem bitcase {i : ℤ} (h : 0 ≤ i ∧ i ≤ 1) : i=0 ∨ i=1 := by omega

private theorem carryBounds {L a b c d : ℝ} {aa bb cc dd i : ℤ} (hiL : L ≤ 1/10)
    (ha : Tap L a aa) (hb : Tap L b bb) (hc : Tap L c cc) (hd : Tap L d dd)
    (eqn : d-3*c+3*b-a=i) : -3 ≤ i ∧ i ≤ 3 := by
  have lo : (-4:ℝ) < i := by linarith [ha.upper,hb.lower,hc.upper,hd.lower]
  have hi : (i:ℝ) < 4 := by linarith [ha.lower,hb.upper,hc.lower,hd.upper]
  have lo' : -4 < i := by exact_mod_cast lo
  have hi' : i < 4 := by exact_mod_cast hi
  omega

set_option maxHeartbeats 4000000 in
/-- All 32 branch words and all compatible integer carry pairs. Finite integer
cases use omega; each contradictory open real polyhedron uses linarith. -/
theorem angularCarries {L a b c d e : ℝ} {aa bb cc dd ee u v i j : ℤ}
    (hiL : L ≤ 1/10)
    (a0 : Tap L a aa) (a1 : Tap L b bb) (a2 : Tap L c cc)
    (a3 : Tap L d dd) (a4 : Tap L e ee)
    (p0 : d-3*c+3*b-a=i) (p1 : e-3*d+3*c-b=j)
    (c0 : i+dd-3*cc+3*bb-aa=4*u) (c1 : j+ee-3*dd+3*cc-bb=4*v) :
    j < i ∨ (i = 0 ∧ j = 0) := by
  have iBound := carryBounds hiL a0 a1 a2 a3 p0
  have jBound := carryBounds hiL a1 a2 a3 a4 p1
  by_contra bad
  have ord : i ≤ j := by omega
  have nz : i ≠ 0 ∨ j ≠ 0 := by omega
  rcases bitcase a0.binary with rfl | rfl <;> rcases bitcase a1.binary with rfl | rfl <;>
    rcases bitcase a2.binary with rfl | rfl <;> rcases bitcase a3.binary with rfl | rfl <;>
    rcases bitcase a4.binary with rfl | rfl
  · -- 00000
    omega
  · -- 00001
    have cases : (i = 0 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a4.extra rfl]
  · -- 00010
    have cases : (i = -1 ∧ j = -1) ∨ (i = -1 ∧ j = 3) ∨ (i = 3 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a3.extra rfl]
  · -- 00011
    have cases : (i = -1 ∧ j = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a3.extra rfl, a4.extra rfl]
  · -- 00100
    have cases : (i = -1 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a2.extra rfl]
  · -- 00101
    have cases : (i = -1 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a2.extra rfl, a4.extra rfl]
  · -- 00110
    have cases : (i = -2 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a2.extra rfl, a3.extra rfl]
  · -- 00111
    have cases : (i = -2 ∧ j = -1) ∨ (i = -2 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a2.extra rfl, a3.extra rfl, a4.extra rfl]
  · -- 01000
    have cases : (i = -3 ∧ j = -3) ∨ (i = -3 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl]
  · -- 01001
    have cases : (i = -3 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl, a4.extra rfl]
  · -- 01010
    omega
  · -- 01011
    have cases : (i = 0 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl, a3.extra rfl, a4.extra rfl]
  · -- 01100
    have cases : (i = 0 ∧ j = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl, a2.extra rfl]
  · -- 01101
    have cases : (i = 0 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl, a2.extra rfl, a4.extra rfl]
  · -- 01110
    have cases : (i = -1 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl, a2.extra rfl, a3.extra rfl]
  · -- 01111
    have cases : (i = -1 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a1.extra rfl, a2.extra rfl, a3.extra rfl, a4.extra rfl]
  · -- 10000
    have cases : (i = -3 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl]
  · -- 10001
    have cases : (i = -3 ∧ j = -1) ∨ (i = -3 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a4.extra rfl]
  · -- 10010
    have cases : (i = 0 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a3.extra rfl]
  · -- 10011
    have cases : (i = 0 ∧ j = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a3.extra rfl, a4.extra rfl]
  · -- 10100
    have cases : (i = 0 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a2.extra rfl]
  · -- 10101
    omega
  · -- 10110
    have cases : (i = -1 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a2.extra rfl, a3.extra rfl]
  · -- 10111
    have cases : (i = -1 ∧ j = -1) ∨ (i = -1 ∧ j = 3) ∨ (i = 3 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a2.extra rfl, a3.extra rfl, a4.extra rfl]
  · -- 11000
    have cases : (i = -2 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl]
  · -- 11001
    have cases : (i = -2 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl, a4.extra rfl]
  · -- 11010
    have cases : (i = -3 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl, a3.extra rfl]
  · -- 11011
    have cases : (i = -3 ∧ j = -1) ∨ (i = -3 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl, a3.extra rfl, a4.extra rfl]
  · -- 11100
    have cases : (i = -3 ∧ j = -2) ∨ (i = -3 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl, a2.extra rfl]
  · -- 11101
    have cases : (i = -3 ∧ j = -3) ∨ (i = -3 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl, a2.extra rfl, a4.extra rfl]
  · -- 11110
    have cases : (i = 0 ∧ j = 1) := by omega
    rcases cases with ⟨rfl,rfl⟩
    all_goals norm_num at p0 p1
    all_goals linarith only [hiL, p0, p1, a0.lower, a0.upper, a1.lower, a1.upper, a2.lower, a2.upper, a3.lower, a3.upper, a4.lower, a4.upper, a0.extra rfl, a1.extra rfl, a2.extra rfl, a3.extra rfl]
  · -- 11111
    omega

def physicalQuadratic (t0 t1 t2 t3 t4 : ℝ) : Prop :=
  (∃ i : ℤ, t3-3*t2+3*t1-t0=i) ∧ (∃ j : ℤ, t4-3*t3+3*t2-t1=j)

/-- The finite lemma applied directly to physical angles. The equal case forces
both consecutive real third differences of the folded coordinates to vanish. -/
theorem physicalAngle {L a b c d e : ℝ} {aa bb cc dd ee : ℤ} (hiL : L ≤ 1/10)
    (a0 : Tap L a aa) (a1 : Tap L b bb) (a2 : Tap L c cc)
    (a3 : Tap L d dd) (a4 : Tap L e ee)
    (tq : physicalQuadratic ((a+1/2+aa)/4) ((b+1/2+bb)/4) ((c+1/2+cc)/4)
      ((d+1/2+dd)/4) ((e+1/2+ee)/4)) :
    e-3*d+3*c-b < d-3*c+3*b-a ∨
      (d-3*c+3*b-a=0 ∧ e-3*d+3*c-b=0) := by
  obtain ⟨⟨u,hu⟩,v,hv⟩ := tq
  let i := 4*u-(dd-3*cc+3*bb-aa)
  let j := 4*v-(ee-3*dd+3*cc-bb)
  have hi : d-3*c+3*b-a=i := by dsimp [i]; push_cast; linarith
  have hj : e-3*d+3*c-b=j := by dsimp [j]; push_cast; linarith
  have h := angularCarries hiL a0 a1 a2 a3 a4 hi hj
    (u:=u) (v:=v) (by dsimp [i]; omega) (by dsimp [j]; omega)
  rw [hi,hj]
  rcases h with lt | ⟨iz,jz⟩
  · exact Or.inl (by exact_mod_cast lt)
  · simp [iz,jz]

noncomputable def rightWidth (L : ℝ) : ℝ := min L ((1/4-5*L)/3)

theorem rightWidthLipschitz (x y : ℝ) : |rightWidth x-rightWidth y| ≤ (5/3)* |x-y| := by
  unfold rightWidth
  rw [abs_le]
  have p := le_abs_self (x-y)
  have n := neg_le_abs (x-y)
  rcases le_total x ((1/4-5*x)/3) with lx | hx <;> rcases le_total y ((1/4-5*y)/3) with ly | hy
  · rw [min_eq_left lx, min_eq_left ly]; constructor <;> linarith
  · rw [min_eq_left lx, min_eq_right hy]; constructor <;> linarith
  · rw [min_eq_right hx, min_eq_left ly]; constructor <;> linarith
  · rw [min_eq_right hx, min_eq_right hy]; constructor <;> linarith

/-- Carry a trimmed point to a single reference profile. The common L below
can be used even when the five original heights differ. -/
theorem toCommon {L Lref y m : ℝ} {j : ℤ} (hj : 0 ≤ j ∧ j ≤ 1)
    (small : |L-Lref| ≤ m) (narrow : |rightWidth L-rightWidth Lref| ≤ m)
    (lo : -4*L+4*m < y) (u0 : j=0 → y < 4*L-4*m)
    (u1 : j=1 → y < 4*rightWidth L-4*m) : Tap Lref y j := by
  have dl := (abs_le.mp small).2
  have dr := (abs_le.mp narrow).2
  have capR : rightWidth Lref ≤ Lref := min_le_left _ _
  have buR : rightWidth Lref ≤ (1/4-5*Lref)/3 := min_le_right _ _
  refine ⟨hj, by linarith, ?_, ?_⟩
  · rcases bitcase hj with h | h
    · linarith [u0 h]
    · linarith [u1 h]
  · intro h
    linarith [u1 h]

/-- Integer second differences vanish for a linear input once the ordinary
folded trajectory is quadratic and its coordinate width is at most 4/5. -/
theorem linearInput {a c e : ℝ} {k : ℤ}
    (a1 : -(2/5) < a) (a2 : a < 2/5)
    (c1 : -(2/5) < c) (c2 : c < 2/5)
    (e1 : -(2/5) < e) (e2 : e < 2/5) (hk : a+e-2*c=4*(k:ℝ)) : k=0 := by
  have kl : (-1:ℝ) < k := by linarith
  have ku : (k:ℝ) < 1 := by linarith
  have il : -1 < k := by exact_mod_cast kl
  have iu : k < 1 := by exact_mod_cast ku
  omega

end TerminalWords
