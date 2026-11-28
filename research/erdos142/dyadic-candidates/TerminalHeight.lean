import Mathlib.Tactic

namespace TerminalHeight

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
    between (-(upperWidth B C s)) (upperWidth B C s) (t-center j)

private theorem noInteger {i j : ℤ} (a : (j:ℝ) < i) (b : (i:ℝ) < (j:ℝ)+1) : False := by
  have a' : j < i := by exact_mod_cast a
  have b' : i < j+1 := by exact_mod_cast b
  omega

theorem heightSign {B C : ℝ} {s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 : ℝ}
    (hB : 0 ≤ B) (hC : C ≤ 1/6)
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
  obtain ⟨g,hg,tg3,tg4⟩ := h1.upper (by linarith)
  obtain ⟨k,hk,tk3,tk4⟩ := h3.upper (by linarith)
  have l0 : 0 ≤ loss B C s0 := le_max_left _ _
  have l4 : 0 ≤ loss B C s4 := le_max_left _ _
  have budget : 3*upperWidth B C s1 + upperWidth B C s3 ≤ loss B C s0 + 3*loss B C s2 := by
    have a : (C-(52/3)*B*s0)/2 ≤ loss B C s0 := le_max_right _ _
    have c : (C-(52/3)*B*s2)/2 ≤ loss B C s2 := le_max_right _ _
    have identity := congrArg (fun x : ℝ => B*x) ei
    unfold upperWidth
    nlinarith only [identity,a,c]
  have mixed : 2*upperWidth B C s1 + 2*upperWidth B C s3 ≤ 1/4+loss B C s0+loss B C s4 := by
    have a : (C-(52/3)*B*s0)/2 ≤ loss B C s0 := le_max_right _ _
    have e : (C-(52/3)*B*s4)/2 ≤ loss B C s4 := le_max_right _ _
    have i0 := congrArg (fun x : ℝ => B*x) ei
    have i1 := congrArg (fun x : ℝ => B*x) ej
    have pos := mul_nonneg hB s2l.le
    unfold upperWidth
    nlinarith only [i0,i1,a,e,pos,hC,l0,l4]
  by_cases same : g = k
  · subst k
    unfold center at tg3 tg4 tk3 tk4
    apply noInteger (i:=v) (j:=g) <;> linarith
  · have shifted : (↑(v+w) : ℝ) = 2*(t1-t3)-t0+t4 := by push_cast; linarith
    rcases hg with rfl | rfl <;> rcases hk with rfl | rfl
    · exact (same rfl).elim
    · norm_num [center] at tg3 tg4 tk3 tk4
      apply noInteger (i:=v+w) (j:= -1) <;> norm_num <;> linarith
    · norm_num [center] at tg3 tg4 tk3 tk4
      apply noInteger (i:=v+w) (j:=0) <;> norm_num <;> linarith
    · exact (same rfl).elim


/-- Upper widths L,R can be chosen by any profile with R ≤ L ≤ the affine
budget. In particular the height argument does not impose the angular cap. -/
theorem upperArc {B C s t L R m : ℝ} {j : ℤ}
    (hm : 0 ≤ m) (hL : L ≤ upperWidth B C s) (hR : R ≤ L)
    (lo : -L+m < t-center j)
    (hi : (j=0 ∧ t-center j < L-m) ∨ (j=1 ∧ t-center j < R-m)) :
    ∃ k : ℤ, (k=0 ∨ k=1) ∧ between (-(upperWidth B C s)) (upperWidth B C s) (t-center k) := by
  rcases hi with ⟨z,up⟩ | ⟨o,up⟩
  · exact ⟨j,Or.inl z,by linarith,by linarith⟩
  · exact ⟨j,Or.inr o,by linarith,by linarith⟩

end TerminalHeight
