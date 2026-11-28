import Mathlib.Tactic

namespace RelativeRigid

abbrev Digit (d : ℤ) : Prop := d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4

def Block (n : ℕ) : Set ℤ :=
  match n with
  | 0 => {0}
  | n+1 => {x | ∃ b ∈ Block n, ∃ d, Digit d ∧ x = 7*b + d}

/-- Preserves every three-term midpoint relation among points in the set. -/
def Mid (X : Set ℤ) (f : ℤ → ℝ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + c = 2*b → f a + f c = 2*f b

def Line (f : ℤ → ℝ) (x : ℤ) : ℝ := f 0 + (x:ℝ)*(f 1 - f 0)

def Rigid (X : Set ℤ) : Prop := ∀ f, Mid X f → ∀ x ∈ X, f x = Line f x

theorem digit_step {n : ℕ} {b d : ℤ} (hb : b ∈ Block n) (hd : Digit d) :
    7*b+d ∈ Block (n+1) := ⟨b,hb,d,hd,rfl⟩

theorem zero_mem (n : ℕ) : (0:ℤ) ∈ Block n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa using digit_step ih (show Digit 0 from Or.inl rfl)

theorem digit_mem (n : ℕ) {d : ℤ} (h : Digit d) : d ∈ Block (n+1) := by
  simpa using digit_step (zero_mem n) h

private theorem digit_line {f : ℤ → ℝ}
    (e1 : f 0+f 2=2*f 1) (e2 : f 0+f 4=2*f 2) {d : ℤ} (h : Digit d) :
    f d = Line f d := by
  rcases h with h|h|h|h <;> subst d <;> unfold Line <;> norm_num <;> linarith

private theorem baseRigid : Rigid (Block 1) := by
  intro f m x hx
  obtain ⟨b, hb, d, hd, hx'⟩ := hx
  have hb' : b=0 := hb
  subst b
  simp only [mul_zero, zero_add] at hx'
  subst x
  exact digit_line
    (m 0 (digit_mem 0 (by decide)) 1 (digit_mem 0 (by decide))
      2 (digit_mem 0 (by decide)) (by decide))
    (m 0 (digit_mem 0 (by decide)) 2 (digit_mem 0 (by decide))
      4 (digit_mem 0 (by decide)) (by decide)) hd

/-- A digit in the units place and a digit in the next place. -/
private theorem two_mem (n : ℕ) {a d : ℤ} (ha : Digit a) (hd : Digit d) :
    7*a+d ∈ Block (n+2) := digit_step (digit_mem n ha) hd

private theorem rigidStep {n : ℕ} (ih : Rigid (Block (n+1))) :
    Rigid (Block (n+2)) := by
  intro f m x hx
  have col (d : ℤ) (hd : Digit d) (b : ℤ) (hb : b ∈ Block (n+1)) :
      f (7*b+d) = f d + (b : ℝ)*(f (7+d)-f d) := by
    have mc : Mid (Block (n+1)) (fun z => f (7*z+d)) := by
      intro a ha b hb c hc eq
      exact m _ (digit_step ha hd) _ (digit_step hb hd) _ (digit_step hc hd) (by omega)
    simpa [Line] using ih _ mc b hb
  have row (a : ℤ) (ha : Digit a) :
      ∀ d, Digit d → f (7*a+d) = f (7*a) + (d:ℝ)*(f (7*a+1)-f (7*a)) := by
    intro d hd
    let g (s : ℤ) := f (7*a+s)
    have e1 : g 0+g 2=2*g 1 := m _ (two_mem n ha (by decide : Digit 0))
      _ (two_mem n ha (by decide : Digit 1)) _ (two_mem n ha (by decide : Digit 2)) (by omega)
    have e2 : g 0+g 4=2*g 2 := m _ (two_mem n ha (by decide : Digit 0))
      _ (two_mem n ha (by decide : Digit 2)) _ (two_mem n ha (by decide : Digit 4)) (by omega)
    simpa [Line,g] using digit_line e1 e2 hd
  have h0 : (0:ℤ) ∈ Block (n+2) := zero_mem _
  have h1 : (1:ℤ) ∈ Block (n+2) := digit_mem _ (by decide)
  have h4 : (4:ℤ) ∈ Block (n+2) := digit_mem _ (by decide)
  have h7 : (7:ℤ) ∈ Block (n+2) := two_mem n (by decide : Digit 1) (by decide : Digit 0)
  have h8 : (8:ℤ) ∈ Block (n+2) := two_mem n (by decide : Digit 1) (by decide : Digit 1)
  have h16 : (16:ℤ) ∈ Block (n+2) := two_mem n (by decide : Digit 2) (by decide : Digit 2)
  have carry := m 1 h1 4 h4 7 h7 (by decide)
  have diag := m 0 h0 8 h8 16 h16 (by decide)
  have r2 := row 0 (by decide) 2 (by decide)
  have r4 := row 0 (by decide) 4 (by decide)
  have r9 := row 1 (by decide) 2 (by decide)
  have c16 := col 2 (by decide) 2 (digit_mem n (by decide))
  norm_num at r2 r4 r9 c16
  have next0 : f 7 = f 0+7*(f 1-f 0) := by linarith
  have next1 : f 8 = f 1+7*(f 1-f 0) := by linarith
  obtain ⟨b,hb,d,hd,rfl⟩ := hx
  have r := row 0 (by decide) d hd
  have s := row 1 (by decide) d hd
  norm_num at r s
  rw [col d hd b hb]
  unfold Line
  push_cast
  rw [next0,next1] at s
  rw [r,s]
  ring

theorem block_rigid (n : ℕ) : Rigid (Block n) := by
  cases n with
  | zero =>
    intro f _ x hx
    have e : x=0 := hx
    simp [e,Line]
  | succ n =>
    induction n with
    | zero => exact baseRigid
    | succ n ih => exact rigidStep ih


abbrev EvenDigit (d : ℤ) : Prop := d=0 ∨ d=2 ∨ d=4

def Scaffold (X A : Set ℤ) : Set ℤ :=
  {x | (∃ b ∈ X, ∃ r, EvenDigit r ∧ x=7*b+r) ∨ (∃ a ∈ A, x=7*a+1)}

private theorem scaffold_even {X A : Set ℤ} {b r : ℤ}
    (hb : b ∈ X) (hr : EvenDigit r) : 7*b+r ∈ Scaffold X A :=
  Or.inl ⟨b,hb,r,hr,rfl⟩

private theorem scaffold_one {X A : Set ℤ} {a : ℤ}
    (h : a ∈ A) : 7*a+1 ∈ Scaffold X A := Or.inr ⟨a,h,rfl⟩

/-- The extra residue class is pinned by two-point sums of the rigid set. -/
theorem scaffold_rigid {X A : Set ℤ} (rig : Rigid X)
    (h0 : (0:ℤ) ∈ X) (h1 : (1:ℤ) ∈ X) (h2 : (2:ℤ) ∈ X) (a1 : (1:ℤ) ∈ A)
    (cover : ∀ a ∈ A, ∃ u ∈ X, ∃ v ∈ X, u+v=2*a)
    {f : ℤ → ℝ} (m : Mid (Scaffold X A) f) :
    ∃ b s : ℝ, ∀ x ∈ Scaffold X A, f x = b+(x:ℝ)*s := by
  have col (r : ℤ) (hr : EvenDigit r) (t : ℤ) (ht : t ∈ X) :
      f (7*t+r) = f r + (t:ℝ)*(f (7+r)-f r) := by
    have mc : Mid X (fun z => f (7*z+r)) := by
      intro a ha b hb c hc eq
      exact m _ (scaffold_even ha hr) _ (scaffold_even hb hr) _ (scaffold_even hc hr) (by omega)
    simpa [Line] using rig _ mc t ht
  have e (z : ℤ) (hz : z ∈ X) (r : ℤ) (hr : EvenDigit r) :
      7*z+r ∈ Scaffold X A := scaffold_even hz hr
  have h8 : (8:ℤ) ∈ Scaffold X A := scaffold_one a1
  have r0 := m _ (e 0 h0 0 (by decide)) _ (e 0 h0 2 (by decide)) _ (e 0 h0 4 (by decide)) (by decide)
  have r1 := m _ (e 1 h1 0 (by decide)) _ (e 1 h1 2 (by decide)) _ (e 1 h1 4 (by decide)) (by decide)
  have d0 := m _ (e 0 h0 0 (by decide)) 8 h8 _ (e 2 h2 2 (by decide)) (by decide)
  have d2 := m _ (e 0 h0 2 (by decide)) 8 h8 _ (e 2 h2 0 (by decide)) (by decide)
  have cc := m _ (e 0 h0 0 (by decide)) _ (e 0 h0 4 (by decide)) 8 h8 (by decide)
  have c14 := col 0 (by decide) 2 h2
  have c16 := col 2 (by decide) 2 h2
  norm_num at r0 r1 d0 d2 cc c14 c16
  let slope := (f 2-f 0)/2
  have init (r : ℤ) (hr : EvenDigit r) : f r=f 0+(r:ℝ)*slope := by
    rcases hr with rfl|rfl|rfl <;> dsimp [slope] <;> linarith
  have jump (r : ℤ) (hr : EvenDigit r) : f (7+r)-f r=7*slope := by
    rcases hr with rfl|rfl|rfl <;> dsimp [slope] <;> linarith
  have even_line (t : ℤ) (ht : t ∈ X) (r : ℤ) (hr : EvenDigit r) :
      f (7*t+r)=f 0+((7*t+r:ℤ):ℝ)*slope := by
    rw [col r hr t ht, jump r hr, init r hr]
    push_cast
    ring
  refine ⟨f 0,slope,?_⟩
  intro x hx
  rcases hx with ⟨t,ht,r,hr,rfl⟩|⟨a,ha,rfl⟩
  · exact even_line t ht r hr
  · obtain ⟨u,hu,v,hv,uv⟩ := cover a ha
    have anchor := m _ (e u hu 0 (by decide)) _ (scaffold_one ha) _ (e v hv 2 (by decide)) (by omega)
    rw [even_line u hu 0 (by decide),even_line v hv 2 (by decide)] at anchor
    have er : (u:ℝ)+(v:ℝ)=2*(a:ℝ) := by exact_mod_cast uv
    push_cast at anchor ⊢
    nlinarith [congrArg (fun t : ℝ => t*slope) er]

theorem block_nonneg {n : ℕ} {x : ℤ} (h : x ∈ Block n) : 0 ≤ x := by
  induction n generalizing x with
  | zero => have hz : x=0 := h; omega
  | succ n ih =>
    obtain ⟨b,hb,d,hd,rfl⟩ := h
    have hn := ih hb
    rcases hd with rfl|rfl|rfl|rfl <;> omega

/-- Every digit point other than zero and one extends a preceding progression. -/
theorem block_predecessors {n : ℕ} {x : ℤ} (h : x ∈ Block n) (hx : 2 ≤ x) :
    ∃ u ∈ Block n, ∃ v ∈ Block n, u<v ∧ v<x ∧ u+x=2*v := by
  induction n generalizing x with
  | zero => have hz : x=0 := h; omega
  | succ n ih =>
    obtain ⟨b,hb,d,hd,rfl⟩ := h
    by_cases big : 2 ≤ b
    · obtain ⟨u,hu,v,hv,uv,vb,ap⟩ := ih hb big
      exact ⟨_,digit_step hu hd,_,digit_step hv hd,by omega,by omega,by omega⟩
    · have bn := block_nonneg hb
      rcases hd with rfl|rfl|rfl|rfl
      · have be : b=1 := by omega
        subst b
        exact ⟨1,digit_mem n (by decide),4,digit_mem n (by decide),by decide,by decide,by decide⟩
      · have be : b=1 := by omega
        subst b
        exact ⟨0,zero_mem _,4,digit_mem n (by decide),by decide,by decide,by decide⟩
      · exact ⟨_,digit_step hb (by decide : Digit 0),_,digit_step hb (by decide : Digit 1),
          by omega,by omega,by omega⟩
      · exact ⟨_,digit_step hb (by decide : Digit 0),_,digit_step hb (by decide : Digit 2),
          by omega,by omega,by omega⟩

def Prefix (n : ℕ) (L : ℤ) : Set ℤ := {x | x ∈ Block n ∧ x ≤ L}

/-- Every initial segment is rigid, even when its last digit block is incomplete. -/
theorem prefix_rigid (n : ℕ) (L : ℤ) : Rigid (Prefix n L) := by
  intro f m x hx
  suffices induct : ∀ k : ℕ, ∀ z ∈ Prefix n L, z.toNat=k → f z=Line f z by
    exact induct _ _ hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz eq
    have non := block_nonneg hz.1
    by_cases zb : 2 ≤ z
    · obtain ⟨u,hu,v,hv,uv,vz,ap⟩ := block_predecessors hz.1 zb
      have un := block_nonneg hu
      have vn := block_nonneg hv
      have hzp : z ≤ L := hz.2
      have up : u ∈ Prefix n L := ⟨hu,by omega⟩
      have vp : v ∈ Prefix n L := ⟨hv,by omega⟩
      have eu := ih u.toNat (by omega) u up rfl
      have ev := ih v.toNat (by omega) v vp rfl
      have rel := m u up v vp z hz ap
      have er : (u:ℝ)+(z:ℝ)=2*(v:ℝ) := by exact_mod_cast ap
      rw [eu,ev] at rel
      unfold Line at rel ⊢
      nlinarith [congrArg (fun t : ℝ => t*(f 1-f 0)) er]
    · have cases : z=0 ∨ z=1 := by omega
      rcases cases with rfl|rfl <;> simp [Line]


/-- All four-term progressions in the set are constant. -/
def FourFree (X : Set ℤ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a+c=2*b → b+d=2*c → a=b

private theorem digit_four {a b c d : ℤ} (ha : Digit a) (hb : Digit b)
    (hc : Digit c) (hd : Digit d) :
    (a+c-2*b)%7=0 → (b+d-2*c)%7=0 → a=b ∧ b=c ∧ c=d := by
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;> decide

private theorem layers_four {S : Set ℤ} {F : ℤ → Set ℤ}
    (rep : ∀ x ∈ S, ∃ r, Digit r ∧ ∃ u ∈ F r, x=7*u+r)
    (free : ∀ r, Digit r → FourFree (F r)) : FourFree S := by
  intro a ha b hb c hc d hd e1 e2
  obtain ⟨ra,da,u,hu,rfl⟩ := rep a ha
  obtain ⟨rb,db,v,hv,rfl⟩ := rep b hb
  obtain ⟨rc,dc,w,hw,rfl⟩ := rep c hc
  obtain ⟨rd,dd,t,ht,rfl⟩ := rep d hd
  obtain ⟨r1,r2,r3⟩ := digit_four da db dc dd (by omega) (by omega)
  subst rb
  subst rc
  subst rd
  have eq := free ra da u hu v hv w hw t ht (by omega) (by omega)
  omega

theorem block_four (n : ℕ) : FourFree (Block n) := by
  induction n with
  | zero =>
    intro a ha b hb c hc d hd _ _
    have ea : a=0 := ha
    have eb : b=0 := hb
    omega
  | succ n ih =>
    apply layers_four (F:=fun _ => Block n)
    · intro x hx
      obtain ⟨b,hb,d,hd,hx⟩ := hx
      exact ⟨d,hd,b,hb,hx⟩
    · exact fun _ _ => ih

theorem scaffold_four {X A : Set ℤ} (fx : FourFree X) (fa : FourFree A) :
    FourFree (Scaffold X A) := by
  apply layers_four (F:=fun r => if r=1 then A else X)
  · intro x hx
    rcases hx with ⟨b,hb,r,hr,rx⟩|⟨a,ha,ra⟩
    · have dr : Digit r := by rcases hr with rfl|rfl|rfl <;> decide
      have nr : r ≠ 1 := by rcases hr with rfl|rfl|rfl <;> decide
      exact ⟨r,dr,b,by simpa [nr] using hb,rx⟩
    · exact ⟨1,by decide,a,by simpa using ha,ra⟩
  · intro r _
    split <;> assumption

private theorem digit_sum {w : ℤ} (hn : 0≤w) (h : w<7) :
    ∃ a, Digit a ∧ ∃ b, Digit b ∧ a+b=w := by
  interval_cases w
  · exact ⟨0,by decide,0,by decide,by decide⟩
  · exact ⟨0,by decide,1,by decide,by decide⟩
  · exact ⟨0,by decide,2,by decide,by decide⟩
  · exact ⟨1,by decide,2,by decide,by decide⟩
  · exact ⟨0,by decide,4,by decide,by decide⟩
  · exact ⟨1,by decide,4,by decide,by decide⟩
  · exact ⟨2,by decide,4,by decide,by decide⟩

theorem block_sum {n : ℕ} {w : ℤ} (hn : 0≤w) (hw : w<7^n) :
    ∃ u ∈ Block n, ∃ v ∈ Block n, u+v=w := by
  induction n generalizing w with
  | zero =>
    norm_num at hw
    exact ⟨0,zero_mem _,0,zero_mem _,by omega⟩
  | succ n ih =>
    rw [pow_succ] at hw
    obtain ⟨u,hu,v,hv,eq⟩ := ih (w:=w/7) (by omega) (by omega)
    obtain ⟨a,ha,b,hb,digit⟩ := digit_sum (w:=w%7) (by omega) (by omega)
    exact ⟨_,digit_step hu ha,_,digit_step hv hb,by omega⟩

theorem prefix_sum {n : ℕ} {w L : ℤ} (hn : 0≤w) (hl : w≤L) (hw : w<7^n) :
    ∃ u ∈ Prefix n L, ∃ v ∈ Prefix n L, u+v=w := by
  obtain ⟨u,hu,v,hv,eq⟩ := block_sum hn hw
  have nu := block_nonneg hu
  have nv := block_nonneg hv
  exact ⟨u,⟨hu,by omega⟩,v,⟨hv,by omega⟩,eq⟩

private theorem power_height (k : ℕ) : (k:ℤ)<7^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have nk : 0≤(k:ℤ) := by positivity
    omega

/-- Relative rigidity for every bounded four-progression-free set containing one.
The set is contained in [0,14*M+4] before the optional translation by one. -/
theorem relative_rigid {M : ℤ} (hM : 1≤M) {A : Set ℤ}
    (a1 : (1:ℤ) ∈ A) (bounded : ∀ a ∈ A, 1≤a ∧ a≤M) (free : FourFree A) :
    ∃ S : Set ℤ, FourFree S ∧
      (∀ a ∈ A, 7*a+1 ∈ S) ∧
      (∀ x ∈ S, 0≤x ∧ x≤14*M+4) ∧
      ∀ f : ℤ → ℝ, Mid S f → ∃ b s : ℝ, ∀ x ∈ S, f x=b+(x:ℝ)*s := by
  let k := (2*M).toNat
  let X := Prefix (k+1) (2*M)
  have height : 2*M < (7:ℤ)^(k+1) := by
    have q := power_height k
    have ke : (k:ℤ)=2*M := by dsimp [k]; omega
    omega
  have fx : FourFree X := by
    intro a ha b hb c hc d hd r s
    exact block_four (k+1) a ha.1 b hb.1 c hc.1 d hd.1 r s
  have dig (z : ℤ) (dz : Digit z) (bound : z≤2*M) : z ∈ X := ⟨digit_mem k dz,bound⟩
  refine ⟨Scaffold X A,scaffold_four fx free,fun _ ha => scaffold_one ha,?_,?_⟩
  · intro x hx
    rcases hx with ⟨b,hb,r,hr,rfl⟩|⟨a,ha,rfl⟩
    · have bn := block_nonneg hb.1
      have bu : b ≤ 2*M := hb.2
      rcases hr with rfl|rfl|rfl <;> omega
    · have ab := bounded a ha
      omega
  · intro f mf
    apply scaffold_rigid (prefix_rigid _ _) (dig 0 (by decide) (by omega))
      (dig 1 (by decide) (by omega)) (dig 2 (by decide) (by omega)) a1 _ mf
    intro a ha
    have ab := bounded a ha
    exact prefix_sum (by omega) (by omega) (by omega)


/-- Recover integral slope and intercept from coordinate gaps two and seven. -/
theorem integral_coefficients {S : Set ℤ} (h0 : (0:ℤ) ∈ S) (h2 : (2:ℤ) ∈ S)
    (h7 : (7:ℤ) ∈ S) {f : ℤ → ℤ} {b s : ℝ}
    (aff : ∀ x ∈ S, (f x:ℝ)=b+(x:ℝ)*s) :
    ∃ u v : ℤ, ∀ x ∈ S, f x=u+x*v := by
  have e0 := aff 0 h0
  have e2 := aff 2 h2
  have e7 := aff 7 h7
  norm_num at e0 e2 e7
  let v := f 7-f 0 - 3*(f 2-f 0)
  have vs : (v:ℝ)=s := by
    dsimp [v]
    push_cast
    linarith
  refine ⟨f 0,v,?_⟩
  intro x hx
  have eq : (f x:ℝ)=(f 0:ℝ)+(x:ℝ)*(v:ℝ) := by rw [vs,e0,aff x hx]
  exact_mod_cast eq

/-- The full (untruncated) n+1-digit construction from the event. -/
theorem full_block_scaffold (n : ℕ) {A : Set ℤ} (a1 : (1:ℤ) ∈ A) (fa : FourFree A)
    (bound : ∀ a ∈ A, 1≤a ∧ a≤((7:ℤ)^(n+1)-1)/2) :
    FourFree (Scaffold (Block (n+1)) A) ∧
      (∀ f : ℤ → ℝ, Mid (Scaffold (Block (n+1)) A) f →
        ∃ b s : ℝ, ∀ x ∈ Scaffold (Block (n+1)) A, f x=b+(x:ℝ)*s) ∧
      (∀ f : ℤ → ℤ, (∀ a ∈ Scaffold (Block (n+1)) A,
            ∀ b ∈ Scaffold (Block (n+1)) A, ∀ c ∈ Scaffold (Block (n+1)) A,
            a+c=2*b → f a+f c=2*f b) →
        ∃ u v : ℤ, ∀ x ∈ Scaffold (Block (n+1)) A, f x=u+x*v) := by
  have cover (a : ℤ) (ha : a ∈ A) :
      ∃ u ∈ Block (n+1), ∃ v ∈ Block (n+1), u+v=2*a := by
    have ab := bound a ha
    exact block_sum (by omega) (by omega)
  have lineProperty (f : ℤ → ℝ) (mf : Mid (Scaffold (Block (n+1)) A) f) :=
    scaffold_rigid (block_rigid _) (zero_mem _) (digit_mem n (by decide : Digit 1))
      (digit_mem n (by decide : Digit 2)) a1 cover mf
  refine ⟨scaffold_four (block_four _) fa,lineProperty,?_⟩
  intro f mf
  have realMid : Mid (Scaffold (Block (n+1)) A) (fun z => (f z:ℝ)) := by
    intro a ha b hb c hc eq
    change (f a:ℝ)+(f c:ℝ)=2*(f b:ℝ)
    exact_mod_cast mf a ha b hb c hc eq
  obtain ⟨b,s,aff⟩ := lineProperty _ realMid
  exact integral_coefficients
    (scaffold_even (zero_mem _) (by decide : EvenDigit 0))
    (scaffold_even (zero_mem _) (by decide : EvenDigit 2))
    (scaffold_even (digit_mem n (by decide : Digit 1)) (by decide : EvenDigit 0)) aff


/-- Integer translation gives the positive-interval convention for arbitrary
nonempty input sets. -/
theorem relative_rigid_interval {M : ℤ} {A : Set ℤ} (nonempty : A.Nonempty)
    (bounded : ∀ a ∈ A, 1≤a ∧ a≤M) (free : FourFree A) :
    ∃ (t : ℤ) (S : Set ℤ), FourFree S ∧
      (∀ a ∈ A, 7*a+t ∈ S) ∧ (∀ x ∈ S, 1≤x ∧ x≤14*M+5) ∧
      ∀ f : ℤ → ℝ, Mid S f → ∃ b s : ℝ, ∀ x ∈ S, f x=b+(x:ℝ)*s := by
  have lb : BddBelow A := ⟨1,fun a ha => (bounded a ha).1⟩
  let m := sInf A
  have mA : m ∈ A := Int.csInf_mem nonempty lb
  have ml (a : ℤ) (ha : a ∈ A) : m≤a := csInf_le lb ha
  have mb := bounded m mA
  let T : Set ℤ := {x | x+m-1 ∈ A}
  have t1 : (1:ℤ) ∈ T := by
    change 1+m-1 ∈ A
    simpa using mA
  have tb (x : ℤ) (hx : x ∈ T) : 1≤x ∧ x≤M := by
    have lower := ml (x+m-1) hx
    have upper := bounded (x+m-1) hx
    omega
  have tf : FourFree T := by
    intro a ha b hb c hc d hd ab bc
    have eq := free _ ha _ hb _ hc _ hd (by omega) (by omega)
    omega
  obtain ⟨U,uf,uc,ub,ua⟩ := relative_rigid (by omega) t1 tb tf
  let S : Set ℤ := {x | x-1 ∈ U}
  refine ⟨9-7*m,S,?_,?_,?_,?_⟩
  · intro a ha b hb c hc d hd ab bc
    have eq := uf (a-1) ha (b-1) hb (c-1) hc (d-1) hd (by omega) (by omega)
    omega
  · intro a ha
    have ta : a-m+1 ∈ T := by
      change a-m+1+m-1 ∈ A
      convert ha using 1
      ring
    change 7*a+(9-7*m)-1 ∈ U
    convert uc _ ta using 1
    ring
  · intro x hx
    have xb := ub (x-1) hx
    omega
  · intro f mf
    have ff : Mid U (fun z => f (z+1)) := by
      intro a ha b hb c hc eq
      have inc (v : ℤ) (hv : v ∈ U) : v+1 ∈ S := by
        change v+1-1 ∈ U
        simpa using hv
      exact mf _ (inc _ ha) _ (inc _ hb) _ (inc _ hc) (by omega)
    obtain ⟨b,s,eq⟩ := ua _ ff
    refine ⟨b-s,s,?_⟩
    intro x hx
    have e := eq (x-1) hx
    simp only [sub_add_cancel,Int.cast_sub,Int.cast_one] at e
    linarith


/-- Transfer the total-function statement to a function defined only on S. -/
theorem intrinsic {S : Set ℤ}
    (rr : ∀ F : ℤ → ℝ, Mid S F → ∃ b s : ℝ, ∀ x ∈ S, F x=b+(x:ℝ)*s)
    (f : S → ℝ) (mid : ∀ x y z : S, (x:ℤ)+(z:ℤ)=2*(y:ℤ) → f x+f z=2*f y) :
    ∃ b s : ℝ, ∀ x : S, f x=b+((x:ℤ):ℝ)*s := by
  classical
  let F (x : ℤ) : ℝ := if h : x ∈ S then f ⟨x,h⟩ else 0
  have mf : Mid S F := by
    intro a ha b hb c hc eq
    simpa [F,ha,hb,hc] using mid ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ eq
  obtain ⟨b,s,aff⟩ := rr F mf
  exact ⟨b,s,fun x => by simpa [F,x.property] using aff x.val x.property⟩

end RelativeRigid

#print axioms RelativeRigid.block_rigid
#print axioms RelativeRigid.prefix_rigid
#print axioms RelativeRigid.full_block_scaffold
#print axioms RelativeRigid.relative_rigid_interval
#print axioms RelativeRigid.intrinsic
