import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2

/-! A single four-free set with short parallel triples from cyclic difference multiplicities. -/

namespace Erdos142PaletteAnchor

open Erdos142 Finset

-- The two interval lemmas below are due to @mucoucah (lower.R3).

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

/-- A four-term modular progression in the set must have zero residue step. -/
def cyclicFree (p : ℕ) (B : Finset ℕ) : Prop :=
  ∀ a d : ℕ, (∀ i < 4, (a+i*d)%p ∈ B) → d%p=0

def cyclicPairs (M : ℕ) (U : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (range M).filter fun t => t∈U ∧ (t+h)%M∈U

def sixStarts (A : Finset ℕ) (d s : ℕ) : Finset ℕ :=
  A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A

/-- An anchor at a scale comparable to the number of complete palette blocks. -/
def AnchorFamily (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (U : Finset ℕ), 0 < M ∧ 2*p*M ≤ n ∧ n ≤ 16*p*M ∧ cyclicFree M U ∧
      ∀ h < M, c*M*((r 4 n : ℝ)/n)^(2+ε) ≤ (cyclicPairs M U h).card

/-- Representatives are used only in the two-floor embedding into the interval. -/
def representatives {M : ℕ} (U : Finset (ZMod M)) : Finset ℕ :=
  (range M).filter fun t => (t : ZMod M) ∈ U

theorem free_representatives {M : ℕ} {U : Finset (ZMod M)}
    (H : ∀ a d : ZMod M, (∀ i : ℕ, i < 4 → a+(i:ZMod M)*d∈U) → d=0) :
    cyclicFree M (representatives U) := by
  intro a d hall
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff d M).mp
  apply H (a:ZMod M)
  intro i hi
  simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] using (mem_filter.mp (hall i hi)).2

theorem pair_count_representatives {M : ℕ} [NeZero M] (U : Finset (ZMod M)) (h : ℕ) :
    (U.filter fun z => z+(h:ZMod M)∈U).card ≤
      (cyclicPairs M (representatives U) h).card := by
  apply card_le_card_of_injOn (ZMod.val : ZMod M → ℕ)
  · intro z hz
    obtain ⟨hzU,hzplus⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr z.val_lt,mem_filter.mpr
      ⟨mem_range.mpr z.val_lt,by simpa only [ZMod.natCast_zmod_val] using hzU⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (NeZero.pos M)),by
        simpa only [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] using hzplus⟩⟩
  · exact (ZMod.val_injective M).injOn

/-- The finite-group form uses an ordinary intersection filter in ZMod M. -/
def ZModAnchorFamily (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (U : Finset (ZMod M)), 0 < M ∧ 2*p*M ≤ n ∧ n ≤ 16*p*M ∧
      (∀ a d : ZMod M, (∀ i : ℕ, i<4 → a+(i:ZMod M)*d∈U) → d=0) ∧
      ∀ h : ZMod M, c*M*((r 4 n : ℝ)/n)^(2+ε) ≤ (U.filter fun z => z+h∈U).card

theorem from_zmod_anchors {p : ℕ} (H : ZModAnchorFamily p) : AnchorFamily p := by
  intro ε hε
  obtain ⟨c,hc,N₀,H⟩ := H ε hε
  refine ⟨c,hc,N₀,?_⟩
  intro n hn
  obtain ⟨M,U,hM,hlo,hhi,hfree,hpairs⟩ := H n hn
  let : NeZero M := ⟨Nat.ne_of_gt hM⟩
  refine ⟨M,representatives U,hM,hlo,hhi,free_representatives hfree,?_⟩
  intro h _
  exact (hpairs (h:ZMod M)).trans (by exact_mod_cast pair_count_representatives U h)

end Erdos142PaletteAnchor

namespace Erdos142PopularTemplates

open Finset

def step (r : ℕ) : ℕ :=
  let t := min r (29-r)
  if t=0 then 1 else if t=3 then 4 else if t≤4 then 3 else if t≤12 then 1 else 2

def lanes (r : ℕ) : Finset ℕ := {0, step r, 2*step r, r, r+step r, r+2*step r}

def residues (r : ℕ) : Finset ℕ := (lanes r).image (· % 29)

theorem step_bounds (r : ℕ) : 0 < step r ∧ step r ≤ 4 := by
  unfold step
  dsimp only
  split_ifs <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem finite_residues (r a d : Fin 29) :
    (∀ i : Fin 4, (a.val+i.val*d.val)%29 ∈ residues r.val) → d.val=0 := by
  have certified : ∀ j : Fin 29, ∀ x∈residues j.val, ∀ y∈residues j.val,
      (2*y+29-x)%29∈residues j.val → (3*y+58-2*x)%29∈residues j.val → x=y := by decide
  intro H
  let x := a.val
  let y := (a.val+d.val)%29
  have hx := a.isLt
  have hd := d.isLt
  have h0 : x∈residues r.val := by
    simpa [x,Nat.mod_eq_of_lt hx] using H 0
  have h1 : y∈residues r.val := by simpa [y] using H 1
  have E2 : (2*y+29-x)%29=(a.val+2*d.val)%29 := by dsimp [x,y]; omega
  have E3 : (3*y+58-2*x)%29=(a.val+3*d.val)%29 := by dsimp [x,y]; omega
  have h2 : (2*y+29-x)%29∈residues r.val := E2 ▸ H 2
  have h3 : (3*y+58-2*x)%29∈residues r.val := E3 ▸ H 3
  have same := certified r x h0 y h1 h2 h3
  dsimp [x,y] at same
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_injective (r : Fin 29) : Set.InjOn (fun z : ℕ => z%29) (lanes r.val) := by
  have h : ∀ j : Fin 29, ∀ x ∈ lanes j.val, ∀ y ∈ lanes j.val, x%29=y%29 → x=y := by
    decide
  intro x hx y hy eq
  exact h r x hx y hy eq

theorem no_step {r a d : ℕ} (hr : r<29)
    (h : ∀ i : Fin 4, (a+i.val*d)%29 ∈ residues r) : d%29=0 := by
  apply finite_residues ⟨r,hr⟩ ⟨a%29,Nat.mod_lt _ (by decide)⟩ ⟨d%29,Nat.mod_lt _ (by decide)⟩
  intro i
  simpa [Nat.add_mod, Nat.mul_mod] using h i

end Erdos142PopularTemplates

namespace Erdos142Palette29

open scoped Classical

open Erdos142 Finset Erdos142PaletteAnchor Erdos142PopularTemplates


/-- Read five binary digits as ternary digits. -/
def label (i : Fin 29) : ℕ :=
  i.val%2 + 3*(i.val/2%2) + 9*(i.val/4%2) + 27*(i.val/8%2) + 81*(i.val/16%2)

theorem label_bound (i : Fin 29) : label i ≤ 121 := by
  unfold label
  omega

set_option maxHeartbeats 4000000 in
theorem label_free (i j k : Fin 29) (hh : label i+label k=2*label j) :
    i=j ∧ j=k := by
  have h : ∀ a b c : Fin 29, label a+label c=2*label b → a=b ∧ b=c := by decide
  exact h i j k hh

theorem digit_bound {r : Fin 29} {b : ℕ} (hb : b∈lanes r.val) : b≤36 := by
  have hs := (step_bounds r.val).2
  have hr := r.isLt
  simp only [lanes,mem_insert,mem_singleton] at hb
  omega

noncomputable def packed (M : ℕ) (U : Finset ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (30000*M)).filter fun x =>
    ∃ (r : Fin 29) (t b : ℕ), t<2*M ∧ t%M∈U ∧ b∈lanes r.val ∧
      x=1+(200*M)*label r+29*t+b

theorem packed_subset {M n : ℕ} {U : Finset ℕ} (hn : 30000*M≤n) :
    packed M U ⊆ Icc 1 n := (filter_subset _ _).trans (Icc_subset_Icc_right hn)

theorem mem_packed {M : ℕ} {U : Finset ℕ} (r : Fin 29) {t b : ℕ} (ht : t<2*M)
    (hu : t%M∈U) (hb : b∈lanes r.val) :
    1+(200*M)*label r+29*t+b∈packed M U := by
  apply mem_filter.mpr
  have hh := Nat.mul_le_mul_left (200*M) (label_bound r)
  have hb' := digit_bound hb
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,r,t,b,ht,hu,hb,rfl⟩

theorem recover_label {Q a b c x y z : ℕ} (hx : 2*x<Q) (hy : 2*y<Q) (hz : 2*z<Q)
    (he : Q*a+x+(Q*c+z)=2*(Q*b+y)) : a+c=2*b := by
  have hQ : 0<Q := by omega
  have hsum : x+z<Q := by omega
  have eq : x+z+Q*(a+c)=2*y+Q*(2*b) := by nlinarith only [he]
  simpa only [Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hsum,
    Nat.div_eq_of_lt hy,Nat.zero_add] using congrArg (· / Q) eq

theorem packed_free {M : ℕ} {U : Finset ℕ} (hfree : cyclicFree M U) :
    ((packed M U : Finset ℕ):Set ℕ).IsAPOfLengthFree 4 := by
  apply (apFree_iff (by decide : 1 < 4)).mpr
  rintro ⟨a,d,hd,hall⟩
  have reps (i : Fin 4) :
      ∃ (r : Fin 29) (t b : ℕ), t<2*M ∧ t%M∈U ∧ b∈lanes r.val ∧
        a+i.val*d=1+(200*M)*label r+29*t+b :=
    (mem_filter.mp (hall i.val i.isLt : a+i.val*d∈packed M U)).2
  choose r t b ht hu hb he using reps
  have hlow (i : Fin 4) : 2*(29*t i+b i)<200*M := by
    have h := ht i
    have g := digit_bound (hb i)
    omega
  have align (i j k : Fin 4) (h : i.val+k.val=2*j.val) : r i=r j ∧ r j=r k := by
    apply label_free
    apply recover_label (hlow i) (hlow j) (hlow k)
    have hh := congrArg (·*d) h
    nlinarith only [hh,he i,he j,he k]
  have hab := align 0 1 2 (by decide)
  have hbc := align 1 2 3 (by decide)
  have hr (i : Fin 4) : r i=r 0 := by
    fin_cases i <;> simp_all
  have row (i : Fin 4) : 29*t i+b i=29*t 0+b 0+i.val*d := by
    have h := he i
    rw [hr i] at h
    have h0 := he 0
    simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero] at h0
    omega
  have dig (i : Fin 4) : b i∈lanes (r 0).val := by simpa only [hr i] using hb i
  have h29 : d%29=0 := by
    apply no_step (r 0).isLt (a:=29*t 0+b 0)
    intro i
    rw [← row i]
    have hmod : (29*t i+b i)%29=b i%29 := by omega
    rw [hmod]
    exact mem_image_of_mem (fun z : ℕ => z%29) (dig i)
  obtain ⟨e,hde⟩ := Nat.dvd_of_mod_eq_zero h29
  have carry (i : Fin 4) : 29*t i+b i=29*(t 0+i.val*e)+b 0 := by
    have hh := row i
    rw [hde] at hh
    nlinarith only [hh]
  have allrows (i : Fin 4) : t i=t 0+i.val*e := by
    have H := carry i
    have E : b i%29=b 0%29 := by omega
    have same := finite_injective (r 0) (dig i) (dig 0) E
    omega
  have hdiv : M ∣ e := Nat.dvd_of_mod_eq_zero (hfree (t 0) e (fun i hi => by
    have hh := hu (⟨i,hi⟩ : Fin 4)
    rw [allrows ⟨i,hi⟩] at hh
    exact hh))
  have hepos : 0<e := by omega
  have hstep := Nat.le_of_dvd hepos hdiv
  have endrow := allrows 3
  have hext := ht 3
  change t 3=t 0+3*e at endrow
  omega


theorem packed_six {M : ℕ} {U : Finset ℕ} (hM : 0<M) (d : ℕ) (hd : d≤29*M) :
    ∃ s : ℕ, 0<s ∧ s≤4 ∧ ∃ h<M,
      (cyclicPairs M U h).card ≤ (sixStarts (packed M U) d s).card := by
  let r : Fin 29 := ⟨d%29,Nat.mod_lt _ (by decide)⟩
  let s := step r.val
  let q := d/29
  have heq : d=29*q+r.val := by
    simpa only [q,r,Nat.add_comm] using (Nat.mod_add_div d 29).symm
  have hq : q≤M := by omega
  let f (t : ℕ) := 1+(200*M)*label r+29*t
  have inj : Function.Injective f := by
    intro x y he
    dsimp only [f] at he
    omega
  obtain ⟨hs,hs'⟩ := step_bounds r.val
  refine ⟨s,hs,hs',q%M,Nat.mod_lt _ hM,?_⟩
  calc
    _ = ((cyclicPairs M U (q%M)).image f).card := (card_image_of_injective _ inj).symm
    _ ≤ _ := card_le_card ?_
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨hlt,hstart,hend⟩ := mem_filter.mp ht
  have htM := mem_range.mp hlt
  have ha : t%M∈U := by simpa only [Nat.mod_eq_of_lt htM] using hstart
  have hz : (t+q)%M∈U := by simpa only [Nat.add_mod_mod] using hend
  have left (b : ℕ) (hb : b∈lanes r.val) : f t+b∈packed M U :=
    mem_packed r (by omega) ha hb
  have right (b : ℕ) (hb : r.val+b∈lanes r.val) : f t+d+b∈packed M U := by
    have H := mem_packed r (by omega : t+q<2*M) hz hb
    have eq : f t+d+b=1+(200*M)*label r+29*(t+q)+(r.val+b) := by
      dsimp only [f]; omega
    exact eq ▸ H
  have l0 := left 0 (by simp [lanes])
  have l1 := left s (by simp [lanes,s])
  have l2 := left (2*s) (by simp [lanes,s])
  have r0 := right 0 (by simp [lanes])
  have r1 := right s (by simp [lanes,s])
  have r2 := right (2*s) (by simp [lanes,s])
  exact mem_filter.mpr ⟨by simpa using l0, l1,l2,by simpa using r0,r1,r2⟩

/-- The construction allows a scale window of almost three orders of magnitude. -/
def IntervalAnchors : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (U : Finset ℕ), 0 < M ∧ 30000*M ≤ n ∧ n ≤ 29000000*M ∧ cyclicFree M U ∧
      ∀ h < M, c*M*((r 4 n : ℝ)/n)^(2+ε) ≤ (cyclicPairs M U h).card

/-- All finite geometry is unconditional. Only the popular-difference cyclic anchor remains. -/
theorem official_h1_of_scale (anchors : IntervalAnchors) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 := by
  intro ε hε
  obtain ⟨a,ha,N₀,H⟩ := anchors ε hε
  let c := min (a/29000000) (1/((N₀:ℝ)+1))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  intro n hn
  let w := ((r 4 n : ℝ)/n)^(2+ε)
  have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  by_cases hlarge : N₀ ≤ n
  · obtain ⟨M,U,hM,hblock,hscale,hfree,counts⟩ := H n hlarge
    refine ⟨packed M U,packed_subset hblock,packed_free hfree,?_⟩
    intro d _ hd
    have hcut : max 1 (n/1000000)≤29*M := by omega
    obtain ⟨s,hs,hs',h,hlt,hcount⟩ := packed_six hM d (hd.trans hcut)
    refine ⟨s,hs,hs',?_⟩
    have hsR : (n:ℝ) ≤ 29000000*M := by exact_mod_cast hscale
    have hscaled : c*n ≤ a*M := calc
      _ ≤ (a/29000000)*n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (a/29000000)*(29000000*M) := mul_le_mul_of_nonneg_left hsR (by positivity)
      _ = _ := by field_simp
    have hc' : c*n*w ≤ (cyclicPairs M U h).card :=
      (mul_le_mul_of_nonneg_right hscaled hw).trans (counts h hlt)
    have hreal : ((cyclicPairs M U h).card:ℝ) ≤ (sixStarts (packed M U) d s).card :=
      by exact_mod_cast hcount
    change c*n*w ≤ 1+(sixStarts (packed M U) d s).card
    linarith
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · apply (apFree_iff (by decide : 1 < 4)).mpr
      rintro ⟨a,d,hd,hall⟩
      simpa using hall 0 (by decide)
    · intro d _ _
      refine ⟨1,by decide,by decide,?_⟩
      obtain ⟨S,hS,_,hs⟩ := exists_maximizer (by decide : 1 < 4) n
      have rk : r 4 n ≤ n := by simpa only [← hs,Nat.card_Icc,Nat.add_sub_cancel_right] using card_le_card hS
      have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
      have hw1 : w ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one hnr).mpr (by exact_mod_cast rk)) (by linarith)
      have hn0 : (n:ℝ) ≤ (N₀:ℝ)+1 := by exact_mod_cast (by omega : n ≤ N₀+1)
      have hcn : c*n ≤ 1 := calc
        _ ≤ (1/((N₀:ℝ)+1))*n := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (1/((N₀:ℝ)+1))*((N₀:ℝ)+1) := mul_le_mul_of_nonneg_left hn0 (by positivity)
        _ = _ := by field_simp
      change c*n*w ≤ _
      simp only [filter_empty,card_empty,Nat.cast_zero,add_zero]
      simpa using (mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ c*(n:ℝ))).trans
        (by simpa using hcn : c*n*1 ≤ 1)

theorem official_h1_of_anchors (anchors : AnchorFamily 65537) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 := by
  apply official_h1_of_scale
  intro ε hε
  obtain ⟨c,hc,N₀,H⟩ := anchors ε hε
  refine ⟨c,hc,N₀,?_⟩
  intro n hn
  obtain ⟨M,U,hM,hlo,hhi,hfree,hpairs⟩ := H n hn
  exact ⟨M,U,hM,by omega,by omega,hfree,hpairs⟩

theorem official_h1_of_zmod_anchors (anchors : ZModAnchorFamily 65537) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 :=
  official_h1_of_anchors (from_zmod_anchors anchors)

end Erdos142Palette29
