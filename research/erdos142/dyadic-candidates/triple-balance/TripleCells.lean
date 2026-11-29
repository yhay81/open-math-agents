import ExactFilling
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Erdos142TripleCells

open Finset
open scoped BigOperators

abbrev Triple := ℕ × ℕ × ℕ

def triples (S : Finset ℕ) : Finset Triple :=
  (S ×ˢ (S ×ˢ S)).filter (fun v => v.1 < v.2.1 ∧ v.1 + v.2.2 = v.2.1 + v.2.1)

theorem mem_triples {S : Finset ℕ} {a b c : ℕ} :
    (a, b, c) ∈ triples S ↔
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ a + c = b + b := by
  simp [triples, and_assoc]

def freeLabels (D : Finset ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a + c = b + b → a = b ∧ b = c

def freeFour (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S → a+3*d ∉ S

def place (l u a : ℕ) : ℕ := 4*l*u + a

def packed (l : ℕ) (D : Finset ℕ) (P : ℕ → Finset ℕ) : Finset ℕ :=
  D.biUnion (fun u => (P u).image (place l u))

theorem mem_packed {l : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ} {x : ℕ} :
    x ∈ packed l D P ↔ ∃ u ∈ D, ∃ a ∈ P u, place l u a = x := by
  simp [packed]

private theorem digit_unique {B u v a b : ℕ} (ha : a < B) (hb : b < B)
    (eq : B*u+a=B*v+b) : u=v ∧ a=b := by
  have hh : u=v := by
    rcases lt_trichotomy u v with hl | hl | hl
    · have ht := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at ht
      omega
    · exact hl
    · have ht := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at ht
      omega
  subst v
  exact ⟨rfl, by omega⟩

private theorem split_mid {l u v w a b c : ℕ} (ha : a < l) (hb : b < l) (hc : c < l)
    (hm : place l u a + place l w c = place l v b + place l v b) :
    u+w=v+v ∧ a+c=b+b := by
  apply digit_unique (B := 4*l) (by omega) (by omega)
  simpa only [place, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm

def shiftTriple (l u : ℕ) (v : Triple) : Triple :=
  (place l u v.1, place l u v.2.1, place l u v.2.2)

theorem triples_packed {l : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ}
    (hd : freeLabels D) (bound : ∀ u ∈ D, ∀ a ∈ P u, a < l) :
    triples (packed l D P) = D.biUnion (fun u => (triples (P u)).image (shiftTriple l u)) := by
  ext ⟨x,y,z⟩
  constructor
  · intro hi
    obtain ⟨hx,hy,hz,hlt,hm⟩ := mem_triples.mp hi
    obtain ⟨u,hu,a,ha,rfl⟩ := mem_packed.mp hx
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_packed.mp hy
    obtain ⟨w,hw,c,hc,rfl⟩ := mem_packed.mp hz
    obtain ⟨he,hlocal⟩ := split_mid (bound _ hu _ ha) (bound _ hv _ hb) (bound _ hw _ hc) hm
    obtain ⟨rfl,rfl⟩ := hd _ hu _ hv _ hw he
    apply Finset.mem_biUnion.mpr
    refine ⟨_,hu,Finset.mem_image.mpr ⟨(a,b,c),mem_triples.mpr ⟨ha,hb,hc,?_,hlocal⟩,rfl⟩⟩
    simpa [place] using hlt
  · intro hi
    obtain ⟨u,hu,himage⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨⟨a,b,c⟩,ht,he⟩ := Finset.mem_image.mp himage
    change (place l u a, place l u b, place l u c) = (x,y,z) at he
    cases he
    obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
    exact mem_triples.mpr ⟨mem_packed.mpr ⟨u,hu,a,ha,rfl⟩,
      mem_packed.mpr ⟨u,hu,b,hb,rfl⟩,mem_packed.mpr ⟨u,hu,c,hc,rfl⟩,
      by simpa [place] using hl, by dsimp [place]; omega⟩

private theorem inject_place (l u : ℕ) : Function.Injective (place l u) := by
  intro a b hab
  simpa [place] using hab

private theorem inject_shift (l u : ℕ) : Function.Injective (shiftTriple l u) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ hh
  simpa [shiftTriple, place] using hh

theorem card_packed {l : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ}
    (bound : ∀ u ∈ D, ∀ a ∈ P u, a < l) :
    (packed l D P).card = ∑ u ∈ D, (P u).card := by
  unfold packed
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun u _ => Finset.card_image_of_injective _ (inject_place l u))
  · intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hy
    have h1 := bound _ hu a ha
    have h2 := bound _ hv b hb
    exact huv (digit_unique (B := 4*l) (by omega) (by omega) he.symm).1

theorem card_triples_packed {l : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ}
    (hd : freeLabels D) (bound : ∀ u ∈ D, ∀ a ∈ P u, a < l) :
    (triples (packed l D P)).card = ∑ u ∈ D, (triples (P u)).card := by
  rw [triples_packed hd bound, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun u _ => Finset.card_image_of_injective _ (inject_shift l u))
  · intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨a,b,c⟩,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a',b',c'⟩,hb,he⟩ := Finset.mem_image.mp hy
    have h1 := bound _ hu _ (mem_triples.mp ha).1
    have h2 := bound _ hv _ (mem_triples.mp hb).1
    have he' := congrArg Prod.fst he
    exact huv (digit_unique (B := 4*l) (a := a) (b := a') (by omega) (by omega) he'.symm).1

theorem freeFour_packed {l : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ}
    (hd : freeLabels D) (bound : ∀ u ∈ D, ∀ a ∈ P u, a < l)
    (localFree : ∀ u ∈ D, freeFour (P u)) : freeFour (packed l D P) := by
  intro x d hpos hx hy hz hv
  obtain ⟨u,hu,a,ha,e0⟩ := mem_packed.mp hx
  obtain ⟨v,hv',b,hb,e1⟩ := mem_packed.mp hy
  obtain ⟨w,hw,c,hc,e2⟩ := mem_packed.mp hz
  obtain ⟨z,hz',f,hf,e3⟩ := mem_packed.mp hv
  have h0 := (split_mid (bound _ hu _ ha) (bound _ hv' _ hb) (bound _ hw _ hc)
    (by omega : place l u a + place l w c = place l v b + place l v b)).1
  have h1 := (split_mid (bound _ hv' _ hb) (bound _ hw _ hc) (bound _ hz' _ hf)
    (by omega : place l v b + place l z f = place l w c + place l w c)).1
  obtain ⟨rfl,rfl⟩ := hd _ hu _ hv' _ hw h0
  obtain ⟨_,rfl⟩ := hd _ hu _ hu _ hz' h1
  dsimp [place] at e0 e1 e2 e3
  apply localFree _ hu a d hpos ha
  · convert hb using 1
    omega
  · convert hc using 1
    omega
  · convert hf using 1
    omega

private theorem sum_choices {X H : Finset ℕ} (hH : H ⊆ X) (W : ℕ) :
    (∑ i ∈ X, if i ∈ H then W else 0) = H.card * W := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hH]
  simp

theorem fill {l n W : ℕ} (L U : Finset ℕ) (P₀ P₁ Q R₀ R₁ V : Finset ℕ)
    (disj : Disjoint L U) (hd : freeLabels (L ∪ U)) (hW : 0 < W)
    (hu : U.card = W-1) (hq : ∀ a ∈ Q, a < l) (hv : ∀ a ∈ V, a < l)
    (fq : freeFour Q) (fv : freeFour V)
    (p0 : P₀ ⊆ Q) (p1 : P₁ ⊆ Q) (r0 : R₀ ⊆ V) (r1 : R₁ ⊆ V)
    (cp0 : P₀.card = n) (cp1 : P₁.card = n) (cr0 : R₀.card = 3) (cr1 : R₁.card = 3)
    (tp0 : (triples P₀).card = 0) (tp1 : (triples P₁).card = W)
    (tr0 : (triples R₀).card = 0) (tr1 : (triples R₁).card = 1) :
    ∃ Z : Finset ℕ, freeFour Z ∧
      Z = packed l (L ∪ U) (fun z => if z ∈ L then Q else V) ∧
      ∀ t < (L.card+1)*W, ∃ A ⊆ Z, A.card = L.card*n + U.card*3 ∧ (triples A).card = t := by
  classical
  let host := fun z => if z ∈ L then Q else V
  have bound : ∀ z ∈ L ∪ U, ∀ a ∈ host z, a < l := by
    intro z _ a h
    by_cases hz : z ∈ L <;> simp [host,hz] at h
    · exact hq _ h
    · exact hv _ h
  refine ⟨packed l (L ∪ U) host,freeFour_packed hd bound ?_,rfl,?_⟩
  · intro z _
    by_cases hz : z ∈ L <;> simp [host,hz,fq,fv]
  intro t ht
  obtain ⟨i,hi,j,hj,he⟩ := Erdos142TripleBalance.two_digit_fill W L.card t hW ht
  obtain ⟨I,hI,cI⟩ := Finset.exists_subset_card_eq (s := L) hi
  obtain ⟨J,hJ,cJ⟩ := Finset.exists_subset_card_eq (s := U) (show j ≤ U.card by omega)
  let P z := if z ∈ L then (if z ∈ I then P₁ else P₀) else (if z ∈ J then R₁ else R₀)
  have sub : ∀ z, P z ⊆ host z := by
    intro z
    by_cases hl : z ∈ L
    · by_cases h : z ∈ I <;> simp [P,host,hl,h,p0,p1]
    · by_cases h : z ∈ J <;> simp [P,host,hl,h,r0,r1]
  have bound' : ∀ z ∈ L ∪ U, ∀ a ∈ P z, a < l := fun z hz a h => bound z hz a (sub z h)
  have uout : ∀ z ∈ U, z ∉ L := fun z hz hl => Finset.disjoint_left.mp disj hl hz
  refine ⟨packed l (L ∪ U) P, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z,hz,a,ha,he'⟩ := mem_packed.mp hx
    exact mem_packed.mpr ⟨z,hz,a,sub z ha,he'⟩
  · rw [card_packed bound', Finset.sum_union disj]
    congr 1
    · calc
        _ = ∑ _z ∈ L, n := Finset.sum_congr rfl (by
          intro z hz
          by_cases h : z ∈ I <;> simp [P,h,hz,cp0,cp1])
        _ = _ := by simp
    · calc
        _ = ∑ _z ∈ U, 3 := Finset.sum_congr rfl (by
          intro z hz
          by_cases h : z ∈ J <;> simp [P,h,uout z hz,cr0,cr1])
        _ = _ := by simp
  · rw [card_triples_packed hd bound', Finset.sum_union disj]
    calc
      _ = (∑ z ∈ L, if z ∈ I then W else 0) + (∑ z ∈ U, if z ∈ J then 1 else 0) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro z hz
          by_cases h : z ∈ I <;> simp [P,h,hz,tp0,tp1]
        · apply Finset.sum_congr rfl
          intro z hz
          by_cases h : z ∈ J <;> simp [P,h,uout z hz,tr0,tr1]
      _ = t := by simpa [sum_choices hI,sum_choices hJ,cI,cJ] using he

def unitLow : Finset ℕ := {0,1,4}
def unitHigh : Finset ℕ := {0,1,2}
def unitHost : Finset ℕ := {0,1,2,4}

theorem unitHost_free : freeFour unitHost := by
  intro x d h hx hy hz hv
  simp [unitHost] at hx hy hz hv
  omega

theorem fill_labels {l n W h : ℕ} (D P₀ P₁ Q : Finset ℕ)
    (hd : freeLabels D) (hW : 0 < W) (hl : 4 < l) (enough : h+(W-1) ≤ D.card)
    (hq : ∀ a ∈ Q, a < l) (fq : freeFour Q) (p0 : P₀ ⊆ Q) (p1 : P₁ ⊆ Q)
    (cp0 : P₀.card = n) (cp1 : P₁.card = n)
    (tp0 : (triples P₀).card = 0) (tp1 : (triples P₁).card = W) :
    ∃ Z ⊆ packed l D (fun _ => Q ∪ unitHost), freeFour Z ∧
      ∀ t < (h+1)*W, ∃ A ⊆ Z, A.card = h*n + (W-1)*3 ∧ (triples A).card = t := by
  classical
  obtain ⟨L,hL,cL⟩ := Finset.exists_subset_card_eq (s := D) (show h ≤ D.card by omega)
  have hc := Finset.card_sdiff_of_subset hL
  obtain ⟨U,hU,cU⟩ := Finset.exists_subset_card_eq (s := D \ L) (show W-1 ≤ (D \ L).card by omega)
  have hdis : Disjoint L U := Finset.disjoint_left.mpr (fun _ h₀ h₁ => (Finset.mem_sdiff.mp (hU h₁)).2 h₀)
  have subs : L ∪ U ⊆ D := Finset.union_subset hL (fun _ hz => (Finset.mem_sdiff.mp (hU hz)).1)
  have labels : freeLabels (L ∪ U) :=
    fun a ha b hb c hc' hm => hd a (subs ha) b (subs hb) c (subs hc') hm
  have hunit : ∀ a ∈ unitHost, a < l := by
    intro a ha
    simp [unitHost] at ha
    omega
  obtain ⟨Z,hZ,eqZ,chooseA⟩ := fill L U P₀ P₁ Q unitLow unitHigh unitHost
    hdis labels hW cU hq hunit fq unitHost_free p0 p1 (by decide) (by decide)
    cp0 cp1 (by decide) (by decide) tp0 tp1 (by decide) (by decide)
  refine ⟨Z,?_,hZ,?_⟩
  · rw [eqZ]
    intro x hx
    obtain ⟨z,hz,a,ha,he⟩ := mem_packed.mp hx
    refine mem_packed.mpr ⟨z,subs hz,a,?_,he⟩
    by_cases h : z ∈ L
    · exact Finset.mem_union_left _ (by simpa [h] using ha)
    · exact Finset.mem_union_right _ (by simpa [h] using ha)
  · simpa [cL,cU] using chooseA

theorem freeLabels_iff (D : Finset ℕ) : freeLabels D ↔ triples D = ∅ := by
  constructor
  · intro hd
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
    have hh := (hd _ ha _ hb _ hc hm).1
    omega
  · intro he a ha b hb c hc hm
    have no (x y z : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
        (hl : x < y) (hm' : x+z=y+y) : False := by
      have hh := mem_triples.mpr ⟨hx,hy,hz,hl,hm'⟩
      simp [he] at hh
    by_cases hl : a < b
    · exact False.elim (no a b c ha hb hc hl hm)
    by_cases hr : c < b
    · exact False.elim (no c b a hc hb ha hr (by omega))
    omega

def edgeOf (v : Triple) : Finset ℕ := {v.1,v.2.1,v.2.2}

def edges (S : Finset ℕ) : Finset (Finset ℕ) := (triples S).image edgeOf

theorem card_edges (S : Finset ℕ) : (edges S).card = (triples S).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,b,c⟩ h₀ ⟨x,y,z⟩ h₁ he
  have hs := mem_triples.mp h₀
  have ht := mem_triples.mp h₁
  change ({a,b,c} : Finset ℕ) = {x,y,z} at he
  have hax : a ∈ ({x,y,z} : Finset ℕ) := he ▸ (by simp)
  have hxa : x ∈ ({a,b,c} : Finset ℕ) := he.symm ▸ (by simp)
  have hcz : c ∈ ({x,y,z} : Finset ℕ) := he ▸ (by simp)
  have hzc : z ∈ ({a,b,c} : Finset ℕ) := he.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hax hxa hcz hzc
  obtain ⟨_,_,_,hl,hm⟩ := hs
  obtain ⟨_,_,_,hl',hm'⟩ := ht
  have e₀ : a = x := by omega
  have e₁ : b = y := by omega
  have e₂ : c = z := by omega
  simp [e₀,e₁,e₂]

theorem packed_lt {l M : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ}
    (hd : ∀ z ∈ D, z < M) (bound : ∀ z ∈ D, ∀ a ∈ P z, a < l) :
    ∀ x ∈ packed l D P, x < 4*l*M := by
  intro x hx
  obtain ⟨z,hz,a,ha,rfl⟩ := mem_packed.mp hx
  have h := bound z hz a ha
  have h' := Nat.mul_le_mul_left (4*l) (Nat.succ_le_of_lt (hd z hz))
  rw [Nat.mul_succ] at h'
  dsimp [place]
  omega

def intervalEdges (n : ℕ) : Finset (Finset ℕ) :=
  (((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun ad => ad.1 + 2*ad.2 ≤ n)).image
    (fun ad => {ad.1,ad.1+ad.2,ad.1+2*ad.2})

theorem intervalEdges_filter {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (intervalEdges n).filter (· ⊆ A) = edges A := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨hi,sub⟩ := Finset.mem_filter.mp hs
    obtain ⟨⟨a,d⟩,hparam,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨had,_⟩ := Finset.mem_filter.mp hparam
    have hd := (Finset.mem_Icc.mp (Finset.mem_product.mp had).2).1
    refine Finset.mem_image.mpr ⟨(a,a+d,a+2*d),mem_triples.mpr ⟨?_,?_,?_,?_,?_⟩,rfl⟩
    · apply sub; simp
    · apply sub; simp
    · apply sub; simp
    · omega
    · omega
  · intro hs
    obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha,hb,hc,hl,hm⟩ := mem_triples.mp ht
    have haa := Finset.mem_Icc.mp (hA ha)
    have hcc := Finset.mem_Icc.mp (hA hc)
    have h₁ : a+(b-a)=b := by omega
    have h₂ : a+2*(b-a)=c := by omega
    apply Finset.mem_filter.mpr
    constructor
    · refine Finset.mem_image.mpr ⟨(a,b-a),Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact Finset.mem_product.mpr ⟨hA ha,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
      · change a+2*(b-a) ≤ n
        omega
      · simp [edgeOf,h₁,h₂]
    · intro v hv
      simp [edgeOf] at hv
      rcases hv with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc

theorem intervalEdges_count {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    ((intervalEdges n).filter (· ⊆ A)).card = (triples A).card := by
  rw [intervalEdges_filter hA,card_edges]

/-- The two disjoint regions used for the exchange set and the adjustment cells. -/
theorem separated_union {l : ℕ} (X Y : Finset ℕ)
    (hx : ∀ a ∈ X, a < l) (hy : ∀ a ∈ Y, a < l) :
    let Z := X ∪ Y.image (4*l + ·)
    Z.card = X.card + Y.card ∧
    (triples Z).card = (triples X).card + (triples Y).card ∧
    (freeFour X → freeFour Y → freeFour Z) := by
  classical
  let D : Finset ℕ := {0,1}
  let P := fun z : ℕ => if z = 0 then X else Y
  have hlabels : freeLabels D := by
    intro a ha b hb c hc hm
    simp [D] at ha hb hc
    omega
  have bound : ∀ z ∈ D, ∀ a ∈ P z, a < l := by
    intro z _ a ha
    by_cases h : z=0
    · exact hx a (by simpa [P,h] using ha)
    · exact hy a (by simpa [P,h] using ha)
  have hp : packed l D P = X ∪ Y.image (4*l + ·) := by
    ext x
    simp [packed,D,P,place]
  have c0 := card_packed bound
  have c1 := card_triples_packed hlabels bound
  dsimp only
  rw [← hp]
  refine ⟨?_,?_,?_⟩
  · simpa [D,P] using c0
  · simpa [D,P] using c1
  · intro fx fy
    apply freeFour_packed hlabels bound
    intro z _
    by_cases h : z=0 <;> simp [P,h,fx,fy]

end Erdos142TripleCells
