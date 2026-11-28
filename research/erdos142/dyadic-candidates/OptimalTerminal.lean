import Mathlib.Tactic

namespace OptimalTerminal

def third (a b c d : ℝ) : ℝ := d - 3*c + 3*b - a

def fourth (a b c d e : ℝ) : ℝ := third b c d e - third a b c d

def quadraticModOne (a b c d e : ℝ) : Prop :=
  (∃ i : ℤ, third a b c d = i) ∧ (∃ j : ℤ, third b c d e = j)

def between (l u x : ℝ) : Prop := l < x ∧ x < u

/-- The sum of the two third differences has coefficient masses three on
each side, so within a common length-one-third interval its integer value is zero. -/
theorem opposite {l u a b c d e : ℝ} (span : u-l ≤ 1/3)
    (ha : between l u a) (hb : between l u b) (hc : between l u c)
    (hd : between l u d) (he : between l u e)
    {i j : ℤ} (ei : third a b c d = i) (ej : third b c d e = j) :
    i+j = 0 ∧ -1 ≤ i ∧ i ≤ 1 := by
  rcases ha with ⟨a1,a2⟩
  rcases hb with ⟨b1,b2⟩
  rcases hc with ⟨c1,c2⟩
  rcases hd with ⟨d1,d2⟩
  rcases he with ⟨e1,e2⟩
  unfold third at ei ej
  have hs1 : (-1:ℝ) < ((i+j:ℤ):ℝ) := by push_cast; linarith
  have hs2 : ((i+j:ℤ):ℝ) < 1 := by push_cast; linarith
  have hi1 : (-2:ℝ) < (i:ℝ) := by linarith
  have hi2 : (i:ℝ) < 2 := by linarith
  have i1 : -1 < i+j := by exact_mod_cast hs1
  have i2 : i+j < 1 := by exact_mod_cast hs2
  have i3 : -2 < i := by exact_mod_cast hi1
  have i4 : i < 2 := by exact_mod_cast hi2
  omega

noncomputable def loss (B C s : ℝ) : ℝ := max 0 ((C-(52/3)*B*s)/2)
noncomputable def upperWidth (B C s : ℝ) : ℝ := (C-(52/3)*B*(s-1/4))/2
noncomputable def center (j : ℤ) : ℝ := 1/8+(j:ℝ)/4

structure Enclosed (B C s t : ℝ) : Prop where
  height : between 0 (4/13) s
  lower : s < 3/13 → between (-1/8+loss B C s) (1/8-loss B C s) t
  upper : 3/13 < s → ∃ j : ℤ, (j = 0 ∨ j = 1) ∧
    between (-(1/16)) (1/16) (t-center j) ∧
    between (-(upperWidth B C s)) (upperWidth B C s) (t-center j)

private theorem noInteger {i j : ℤ} (a : (j:ℝ) < i) (b : (i:ℝ) < (j:ℝ)+1) : False := by
  have a' : j < i := by exact_mod_cast a
  have b' : i < j+1 := by exact_mod_cast b
  omega

theorem heightSign {B C : ℝ} {s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 : ℝ}
    (h0 : Enclosed B C s0 t0) (h1 : Enclosed B C s1 t1) (h2 : Enclosed B C s2 t2)
    (h3 : Enclosed B C s3 t3) (h4 : Enclosed B C s4 t4)
    (sq : quadraticModOne s0 s1 s2 s3 s4) (tq : quadraticModOne t0 t1 t2 t3 t4) :
    0 ≤ fourth s0 s1 s2 s3 s4 := by
  obtain ⟨⟨i,ei⟩,j,ej⟩ := sq
  obtain ⟨⟨v,ev⟩,w,ew⟩ := tq
  by_contra! neg
  unfold fourth at neg
  rw [ei,ej] at neg
  have neg' : j < i := by exact_mod_cast (sub_neg.mp neg)
  obtain ⟨os,lb,ub⟩ := opposite (by norm_num) h0.height h1.height h2.height h3.height h4.height ei ej
  have ie : i = 1 := by omega
  have je : j = -1 := by omega
  subst i
  subst j
  norm_num [third] at ei ej ev ew
  obtain ⟨s0l,s0u⟩ := h0.height
  obtain ⟨s1l,s1u⟩ := h1.height
  obtain ⟨s2l,s2u⟩ := h2.height
  obtain ⟨s3l,s3u⟩ := h3.height
  obtain ⟨s4l,s4u⟩ := h4.height
  obtain ⟨t0l,t0u⟩ := h0.lower (by linarith)
  obtain ⟨t2l,t2u⟩ := h2.lower (by linarith)
  obtain ⟨t4l,t4u⟩ := h4.lower (by linarith)
  obtain ⟨g,hg,⟨tg1,tg2⟩,tg3,tg4⟩ := h1.upper (by linarith)
  obtain ⟨k,hk,⟨tk1,tk2⟩,tk3,tk4⟩ := h3.upper (by linarith)
  have l0 : 0 ≤ loss B C s0 := le_max_left _ _
  have l4 : 0 ≤ loss B C s4 := le_max_left _ _
  have budget : 3*upperWidth B C s1 + upperWidth B C s3 ≤ loss B C s0 + 3*loss B C s2 := by
    have a : (C-(52/3)*B*s0)/2 ≤ loss B C s0 := le_max_right _ _
    have c : (C-(52/3)*B*s2)/2 ≤ loss B C s2 := le_max_right _ _
    have identity := congrArg (fun x : ℝ => B*x) ei
    unfold upperWidth
    nlinarith only [identity,a,c]
  by_cases same : g = k
  · subst k
    unfold center at tg3 tg4 tk3 tk4
    apply noInteger (i:=v) (j:=g) <;> linarith
  · have shifted : (↑(v+w) : ℝ) = 2*(t1-t3)-t0+t4 := by push_cast; linarith
    rcases hg with rfl | rfl <;> rcases hk with rfl | rfl
    · exact (same rfl).elim
    · norm_num [center] at tg1 tg2 tk1 tk2
      apply noInteger (i:=v+w) (j:= -1) <;> norm_num <;> linarith
    · norm_num [center] at tg1 tg2 tk1 tk2
      apply noInteger (i:=v+w) (j:=0) <;> norm_num <;> linarith
    · exact (same rfl).elim


/-- For every increasing pair of integer third differences in {-1,0,1}, the
middle point is on branch one. The other four tags need not be classified. -/
theorem binaryMiddle (a b c d e i j u v : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hi : -1 ≤ i ∧ i ≤ 1)
    (hj : -1 ≤ j ∧ j ≤ 1) (hij : i < j)
    (h0 : i+d-3*c+3*b-a = 4*u) (h1 : j+e-3*d+3*c-b = 4*v) : c = 1 := by
  have residue (x y n : ℤ) (lx : -2 ≤ x) (ux : x ≤ 2) (ly : -1 ≤ y)
      (uy : y ≤ 1) (eqn : x=y+4*n) : x=y := by omega
  have a0 : d+c-b-a = -i := residue _ _ (u+c-b) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have a1 : e+d-c-b = -j := residue _ _ (v+d-c) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  omega

theorem thirdBounds {l u a b c d : ℝ} (span : u-l ≤ 1/2) (ha : between l u a)
    (hb : between l u b) (hc : between l u c) (hd : between l u d)
    {z : ℤ} (hz : third a b c d = z) : -1 ≤ z ∧ z ≤ 1 := by
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  obtain ⟨cl,cu⟩ := hc
  obtain ⟨dl,du⟩ := hd
  unfold third at hz
  have zl : (-2:ℝ) < z := by linarith
  have zu : (z:ℝ) < 2 := by linarith
  have il : -2 < z := by exact_mod_cast zl
  have iu : z < 2 := by exact_mod_cast zu
  omega

/-- The two upper arcs have a common left half-width L, with right
half-width L on branch zero and R on branch one. -/
structure Upper (y : ℝ) (j : ℤ) (L R margin : ℝ) : Prop where
  binary : 0 ≤ j ∧ j ≤ 1
  width : L ≤ 1/16
  narrower : R ≤ L
  lower : -4*L+4*margin < y
  upper0 : j = 0 → y < 4*L-4*margin
  upper1 : j = 1 → y < 4*R-4*margin

private theorem trimRange {y L R m : ℝ} {j : ℤ} (hm : 0 ≤ m) (h : Upper y j L R m) :
    between (-(1/4)) (1/4) y := by
  refine ⟨by linarith [h.width,h.lower], ?_⟩
  have hj := h.binary
  rcases (show j=0 ∨ j=1 by omega) with v | v
  · linarith [h.upper0 v, h.width]
  · linarith [h.upper1 v, h.width, h.narrower]

private theorem upperCommon {y L R m : ℝ} {j : ℤ} (h : Upper y j L R m) :
    y < 4*L-4*m := by
  have hj := h.binary
  rcases (show j=0 ∨ j=1 by omega) with v | v
  · exact h.upper0 v
  · linarith [h.upper1 v, h.narrower]

theorem endpointComparison {a b c d lA lB lC lD rC m : ℝ}
    (near : (lA-lC)+3*(lB-lC)+(lD-lC) ≤ 8*m)
    (budget : 5*lC+3*rC ≤ 1/4) (ha : a < 4*lA-4*m) (hc : c < 4*rC-4*m)
    (hb : -4*lB+4*m < b) (hd : -4*lD+4*m < d) :
    a+3*c < 1+3*b+d := by linarith

theorem angleSign {a b c d e : ℝ} {aa bb cc dd ee : ℤ}
    {lA lB lC lD lE rA rB rC rD rE m : ℝ} (hm : 0 ≤ m)
    (near : (lA-lC)+3*(lB-lC)+(lD-lC) ≤ 8*m)
    (reverseNear : (lE-lC)+3*(lD-lC)+(lB-lC) ≤ 8*m)
    (budget : 5*lC+3*rC ≤ 1/4)
    (ha : Upper a aa lA rA m) (hb : Upper b bb lB rB m) (hc : Upper c cc lC rC m)
    (hd : Upper d dd lD rD m) (he : Upper e ee lE rE m)
    (tq : quadraticModOne ((a+1/2+aa)/4) ((b+1/2+bb)/4) ((c+1/2+cc)/4)
        ((d+1/2+dd)/4) ((e+1/2+ee)/4)) :
    fourth a b c d e ≤ 0 := by
  obtain ⟨⟨i,ei⟩,j,ej⟩ := tq
  let z0 := 4*i - (dd-3*cc+3*bb-aa)
  let z1 := 4*j - (ee-3*dd+3*cc-bb)
  have p0 : third a b c d = z0 := by
    dsimp [z0]
    push_cast
    unfold third at ei ⊢
    linarith
  have p1 : third b c d e = z1 := by
    dsimp [z1]
    push_cast
    unfold third at ej ⊢
    linarith
  have bounds0 := thirdBounds (by norm_num) (trimRange hm ha) (trimRange hm hb)
    (trimRange hm hc) (trimRange hm hd) p0
  have bounds1 := thirdBounds (by norm_num) (trimRange hm hb) (trimRange hm hc)
    (trimRange hm hd) (trimRange hm he) p1
  by_contra! pos
  unfold fourth at pos
  rw [p0,p1] at pos
  have lt : z0 < z1 := by exact_mod_cast (sub_pos.mp pos)
  have mid := binaryMiddle aa bb cc dd ee z0 z1 i j ha.binary hb.binary hc.binary hd.binary
    he.binary bounds0 bounds1 lt (by dsimp [z0]; omega) (by dsimp [z1]; omega)
  have cu := hc.upper1 mid
  rcases (show z0 = -1 ∨ z1 = 1 by omega) with z0e | z1e
  · rw [z0e] at p0
    norm_num [third] at p0
    have endBound := endpointComparison near budget (upperCommon ha) cu hb.lower hd.lower
    linarith
  · rw [z1e] at p1
    norm_num [third] at p1
    have endBound := endpointComparison reverseNear budget (upperCommon he) cu hd.lower hb.lower
    linarith

/-- Magnitude less than one makes each integer third difference zero. -/
theorem flat {l u a b c d : ℝ} (span : u-l ≤ 1/4)
    (ha : between l u a) (hb : between l u b) (hc : between l u c) (hd : between l u d)
    {v : ℤ} (hv : third a b c d = v) : third a b c d = 0 := by
  obtain ⟨a1,a2⟩ := ha
  obtain ⟨b1,b2⟩ := hb
  obtain ⟨c1,c2⟩ := hc
  obtain ⟨d1,d2⟩ := hd
  have hlow : (-1:ℝ) < v := by unfold third at hv; linarith
  have hhigh : (v:ℝ) < 1 := by unfold third at hv; linarith
  have vlo : -1 < v := by exact_mod_cast hlow
  have vhi : v < 1 := by exact_mod_cast hhigh
  rw [hv, show v=0 by omega]
  norm_num

/-- The profile used at the optimized parameters. For upper coordinates,
these inequalities immediately feed the two geometric certificates above. -/
noncomputable def leftWidth (B C s : ℝ) := min (upperWidth B C s) (1/16)
noncomputable def rightWidth (L : ℝ) := min L ((1/4-5*L)/3)

theorem profileBounds (B C s : ℝ) :
    let L := leftWidth B C s
    let R := rightWidth L
    L ≤ upperWidth B C s ∧ L ≤ 1/16 ∧ R ≤ L ∧ 5*L+3*R ≤ 1/4 := by
  let L := leftWidth B C s
  have h : rightWidth L ≤ (1/4-5*L)/3 := min_le_right _ _
  exact ⟨min_le_left _ _, min_le_right _ _, min_le_left _ _, by linarith⟩

def upperArc (B C s t margin : ℝ) (j : ℤ) : Prop :=
  let L := leftWidth B C s
  (-L+margin < t-center j) ∧
    ((j=0 ∧ t-center j < L-margin) ∨ (j=1 ∧ t-center j < rightWidth L-margin))

def physical (B C s t margin : ℝ) : Prop := between 0 (4/13) s ∧
  ((s < 3/13 ∧ between (-1/8+loss B C s) (1/8-loss B C s) t) ∨
    (3/13 < s ∧ ∃ j : ℤ, upperArc B C s t margin j))

theorem physicalEnclosed {B C s t m : ℝ} (hm : 0 ≤ m) (h : physical B C s t m) :
    Enclosed B C s t := by
  obtain ⟨hr,h⟩ := h
  refine ⟨hr, ?_, ?_⟩
  · intro small
    rcases h with h | h
    · exact h.2
    · linarith [h.1]
  · intro big
    rcases h with h | ⟨_,j,lo,hj⟩
    · linarith [h.1]
    have ⟨w,c,r,_⟩ := profileBounds B C s
    rcases hj with ⟨j0,hi⟩ | ⟨j1,hi⟩
    · exact ⟨j, Or.inl j0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨j, Or.inr j1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

noncomputable def branch (t : ℝ) : ℤ := if t < 1/4 then 0 else 1
noncomputable def folded (t : ℝ) : ℝ := 4*t-1/2-(branch t : ℝ)

theorem upperTrimmed {B C s t m : ℝ} (hm : 0 ≤ m) (big : 3/13 < s) (h : physical B C s t m) :
    Upper (folded t) (branch t) (leftWidth B C s) (rightWidth (leftWidth B C s)) m := by
  obtain ⟨_,hl | ⟨_,j,lo,hj⟩⟩ := h
  · linarith [hl.1]
  have ⟨_,cap,rhi,_⟩ := profileBounds B C s
  rcases hj with ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  · norm_num [center] at lo hi
    have ch : branch t = 0 := if_pos (by linarith)
    unfold folded
    rw [ch]
    norm_num
    exact ⟨by omega, cap, rhi, by linarith, fun _ => by linarith, fun h => by omega⟩
  · norm_num [center] at lo hi
    have ch : branch t = 1 := if_neg (by linarith)
    unfold folded
    rw [ch]
    norm_num
    exact ⟨by omega, cap, rhi, by linarith, fun h => by omega, fun _ => by linarith⟩

theorem leftWidthLipschitz (B C s t : ℝ) :
    |leftWidth B C s-leftWidth B C t| ≤ (26/3)* |B| * |s-t| := by
  have clip (a b c : ℝ) : |min a c-min b c| ≤ |a-b| := by
    rw [abs_le]
    have p := le_abs_self (a-b)
    have n := neg_le_abs (a-b)
    rcases le_total a c with ac | ca <;> rcases le_total b c with bc | cb
    · rw [min_eq_left ac, min_eq_left bc]; constructor <;> linarith
    · rw [min_eq_left ac, min_eq_right cb]; constructor <;> linarith
    · rw [min_eq_right ca, min_eq_left bc]; constructor <;> linarith
    · rw [min_eq_right ca, min_eq_right cb]; constructor <;> linarith
  have eqn : upperWidth B C s-upperWidth B C t = -(26/3)*B*(s-t) := by unfold upperWidth; ring
  calc
    _ ≤ |upperWidth B C s-upperWidth B C t| := clip _ _ _
    _ = _ := by rw [eqn, abs_mul, abs_mul]; norm_num

theorem physicalHeight {B C s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 m : ℝ} (hm : 0 ≤ m)
    (h0 : physical B C s0 t0 m) (h1 : physical B C s1 t1 m) (h2 : physical B C s2 t2 m)
    (h3 : physical B C s3 t3 m) (h4 : physical B C s4 t4 m)
    (sq : quadraticModOne s0 s1 s2 s3 s4) (tq : quadraticModOne t0 t1 t2 t3 t4) :
    0 ≤ fourth s0 s1 s2 s3 s4 :=
  heightSign (physicalEnclosed hm h0) (physicalEnclosed hm h1) (physicalEnclosed hm h2)
    (physicalEnclosed hm h3) (physicalEnclosed hm h4) sq tq

theorem physicalAngle {B C s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 m : ℝ} (hm : 0 ≤ m)
    (h0 : physical B C s0 t0 m) (h1 : physical B C s1 t1 m) (h2 : physical B C s2 t2 m)
    (h3 : physical B C s3 t3 m) (h4 : physical B C s4 t4 m)
    (r0 : 3/13 < s0) (r1 : 3/13 < s1) (r2 : 3/13 < s2) (r3 : 3/13 < s3) (r4 : 3/13 < s4)
    (near : (26/3)* |B| * (|s0-s2| + 3* |s1-s2| + |s3-s2|) ≤ 8*m)
    (rev : (26/3)* |B| * (|s4-s2| + 3* |s3-s2| + |s1-s2|) ≤ 8*m)
    (tq : quadraticModOne t0 t1 t2 t3 t4) :
    fourth (folded t0) (folded t1) (folded t2) (folded t3) (folded t4) ≤ 0 := by
  have g (s : ℝ) : leftWidth B C s-leftWidth B C s2 ≤ (26/3)* |B| * |s-s2| :=
    (le_abs_self _).trans (leftWidthLipschitz B C s s2)
  have sumBound : (leftWidth B C s0-leftWidth B C s2)+3*(leftWidth B C s1-leftWidth B C s2)+
      (leftWidth B C s3-leftWidth B C s2) ≤ 8*m := by
    linarith only [near, g s0, g s1, g s3]
  have rep (x : ℝ) : (folded x+1/2+branch x)/4 = x := by unfold folded; ring
  have revBound : (leftWidth B C s4-leftWidth B C s2)+3*(leftWidth B C s3-leftWidth B C s2)+
      (leftWidth B C s1-leftWidth B C s2) ≤ 8*m := by
    linarith only [rev, g s4, g s3, g s1]
  exact angleSign hm sumBound revBound (profileBounds B C s2).2.2.2
    (upperTrimmed hm r0 h0) (upperTrimmed hm r1 h1) (upperTrimmed hm r2 h2)
    (upperTrimmed hm r3 h3) (upperTrimmed hm r4 h4) (by simpa only [rep] using tq)

/-- With support width one half, equal integer third differences are both
zero: their even sum has absolute value strictly below two. -/
theorem flatAfterFourth {l u a b c d e : ℝ} (span : u-l ≤ 1/2)
    (ha : between l u a) (hb : between l u b)
    (hd : between l u d) (he : between l u e) (q : quadraticModOne a b c d e)
    (f : fourth a b c d e = 0) : third a b c d = 0 ∧ third b c d e = 0 := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := q
  have heq : i=j := by
    have v : (i:ℝ) = j := by unfold fourth at f; linarith
    exact_mod_cast v
  have zl : (-2:ℝ) < ((i+j:ℤ):ℝ) := by
    push_cast
    unfold third at hi hj
    linarith [ha.2,hb.1,hd.2,he.1]
  have zu : ((i+j:ℤ):ℝ) < 2 := by
    push_cast
    unfold third at hi hj
    linarith [ha.1,hb.2,hd.1,he.2]
  have il : -2 < i+j := by exact_mod_cast zl
  have iu : i+j < 2 := by exact_mod_cast zu
  have iz : i=0 := by omega
  have jz : j=0 := by omega
  simp [hi,hj,iz,jz]

theorem secondFlat {l u a b c : ℝ} (span : u-l ≤ 1/2)
    (ha : between l u a) (hb : between l u b) (hc : between l u c)
    {i : ℤ} (hi : c-2*b+a=i) : c-2*b+a=0 := by
  have zl : (-1:ℝ) < i := by linarith [ha.1,hb.2,hc.1]
  have zu : (i:ℝ) < 1 := by linarith [ha.2,hb.1,hc.2]
  have il : -1 < i := by exact_mod_cast zl
  have iu : i < 1 := by exact_mod_cast zu
  rw [hi,show i=0 by omega]
  norm_num

theorem parameters : 3*(1/4+(3/52):ℝ) < 1 ∧ 4*(3/52:ℝ) = 1/4-(3/52)/3 := by norm_num

end OptimalTerminal
