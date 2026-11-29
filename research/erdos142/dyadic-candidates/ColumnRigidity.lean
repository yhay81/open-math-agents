import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Fiber sizes of minimal plane blockers whose consecutive column shears are also blockers. -/
namespace Erdos142ColumnRigidity
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p
abbrev Pt (p : ℕ) := F p × F p

noncomputable def moment (B : Finset (Pt p)) (c : Pt p → F p) (i j : ℕ) : F p :=
  ∑ u, ∑ v, u^i*v^j*∏ b∈B,(u*b.1+v-c b)

lemma expand (B : Finset (Pt p)) (c : Pt p → F p) {b : Pt p} (hb : b∉B) (i j : ℕ) :
    moment (insert b B) c i j =
    b.1*moment B c (i+1) j + moment B c i (j+1) - c b*moment B c i j := by
  classical
  simp only [moment,prod_insert hb,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,pow_succ]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

lemma low (B : Finset (Pt p)) (c : Pt p → F p) (i j : ℕ)
    (h : B.card+i+j<2*(p-1)) : moment B c i j=0 := by
  classical
  induction B using Finset.induction_on generalizing i j with
  | empty =>
    simp only [card_empty,zero_add] at h
    have one (n:ℕ) (hn:n<p-1) : ∑ u : F p,u^n=0 :=
      FiniteField.sum_pow_lt_card_sub_one (F p) n (by simpa [F,ZMod.card] using hn)
    simp only [moment,prod_empty,mul_one,← Finset.mul_sum,← Finset.sum_mul]
    rcases (show i<p-1 ∨ j<p-1 by omega) with hi|hj
    · rw [one _ hi,zero_mul]
    · rw [one _ hj,mul_zero]
  | @insert b S hb ih =>
    rw [card_insert_of_notMem hb] at h
    rw [expand _ _ hb,ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]
    ring

lemma top (B : Finset (Pt p)) (c : Pt p → F p) (i j : ℕ)
    (h : B.card+i+j≤2*(p-1)) : moment B c i j = moment B (fun _ => 0) i j := by
  classical
  induction B using Finset.induction_on generalizing i j with
  | empty => simp [moment]
  | @insert b S hb ih =>
    rw [card_insert_of_notMem hb] at h
    rw [expand _ _ hb,expand _ _ hb,low _ c i j (by omega),ih (i+1) j (by omega),
        ih i (j+1) (by omega)]
    ring

lemma full_top (B : Finset (Pt p)) (c : Pt p → F p) (hc:B.card=2*(p-1))
    (hcol:∀ x:F p,∃ b∈B,b.1=x) : moment B c 0 0 = -1 := by
  classical
  rw [top _ _ _ _ (by omega)]
  have hp := (Fact.out : p.Prime).one_lt
  have val (u v:F p) : (∏ b∈B,(u*b.1+v-(0:F p))) =
      if u=0 then (if v=0 then 0 else 1) else 0 := by
    by_cases hu:u=0
    · subst u
      simp only [zero_mul,zero_add,sub_zero,prod_const,if_true,hc]
      by_cases hv:v=0
      · simp [hv,show 2*(p-1)≠0 by omega]
      · rw [if_neg hv,Nat.mul_comm, pow_mul,ZMod.pow_card_sub_one_eq_one hv,one_pow]
    · rw [if_neg hu]
      obtain ⟨b,hb,he⟩ := hcol (-v/u)
      apply Finset.prod_eq_zero hb
      rw [he]
      field_simp
      ring
  simp only [moment,pow_zero,one_mul,val]
  have vtotal : (∑ v:F p, if v=0 then (0:F p) else 1) = -1 := by
    have e (v:F p) : (if v=0 then (0:F p) else 1) = 1 - (if v=0 then 1 else 0) := by
      by_cases hv:v=0 <;> simp [hv]
    simp [e,sum_sub_distrib,F,ZMod.card]
  have eq (u:F p) : (∑ v:F p, if u=0 then (if v=0 then (0:F p) else 1) else 0) =
      if u=0 then -1 else 0 := by
    by_cases hu:u=0 <;> simp [hu,vtotal]
  simp [eq]

noncomputable def values (c:Pt p→F p) (D:Finset (Pt p)) (b:Pt p) : F p :=
  c b + if b∈D then 1 else 0

lemma update (B D : Finset (Pt p)) (c:Pt p→F p) {b:Pt p} (hb:b∈B) (hd:b∉D) :
    moment B (values c (insert b D)) 0 0 =
      moment B (values c D) 0 0 - moment (B.erase b) (values c D) 0 0 := by
  classical
  simp only [moment,pow_zero,one_mul,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  conv_lhs => rw [← insert_erase hb,prod_insert (notMem_erase b B)]
  conv_rhs => lhs; rw [← insert_erase hb,prod_insert (notMem_erase b B)]
  have eq : (∏ a∈B.erase b, (u*a.1+v-values c (insert b D) a)) =
      ∏ a∈B.erase b, (u*a.1+v-values c D a) := by
    apply prod_congr rfl
    intro a ha
    simp [values,(mem_erase.mp ha).1]
  rw [eq]
  simp only [values,mem_insert_self,if_true,if_neg hd,add_zero]
  ring

theorem columns (B : Finset (Pt p)) (hcard:B.card=2*p-1)
    (vertical : ∀ x:F p,∃ y:F p,(x,y)∈B)
    (sheared : ∀ (t:ℕ),t≤p → ∀ m c:F p,∃ b∈B,
      b.2+(if t≤b.1.val then 1 else 0)=c+m*b.1) :
    ∀ x:F p,(B.filter (fun b => b.1=x)).card=1 ∨ (B.filter (fun b => b.1=x)).card=p := by
  classical
  intro x
  let K := B.filter (fun b => b.1=x)
  change K.card=1 ∨ K.card=p
  obtain ⟨y,hy⟩ := vertical x
  have hk : 0<K.card := card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨hy,rfl⟩⟩
  by_cases he:K.card=1
  · exact Or.inl he
  right
  have h2 : 1<K.card := by omega
  have cap : K.card≤p := by
    have inj : Set.InjOn (fun b:Pt p => b.2) K := by
      intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    simpa [F,ZMod.card] using (card_le_card_of_injOn (fun b:Pt p => b.2)
      (t:=(univ:Finset (F p))) (fun _ _ => mem_univ _) inj)
  let c (b:Pt p) : F p := b.2+if x.val+1≤b.1.val then 1 else 0
  have vanish (t:ℕ) (ht:t≤p) :
      moment B (fun b => b.2+if t≤b.1.val then 1 else 0) 0 0=0 := by
    have prod (u v:F p) : (∏ b∈B,(u*b.1+v-(b.2+if t≤b.1.val then 1 else 0)))=0 := by
      obtain ⟨b,hb,e⟩ := sheared t ht u v
      apply prod_eq_zero hb
      linear_combination -e
    simp [moment,prod]
  have hp := (Fact.out : p.Prime).one_lt
  have xv := x.val_lt
  have accum (D:Finset (Pt p)) (hD:D⊆K) :
      moment B (values c D) 0 0 = (D.card:F p) := by
    induction D using Finset.induction_on with
    | empty =>
      have empty_eq : values c ∅ = c := by funext b; simp [values]
      rw [empty_eq,card_empty,Nat.cast_zero]
      exact vanish (x.val+1) (by omega)
    | @insert b D hb ih =>
      have hbK := hD (mem_insert_self b D)
      have hbB := (mem_filter.mp hbK).1
      have hD' := (insert_subset_iff.mp hD).2
      have eraseCol (z:F p) : ∃ a∈B.erase b,a.1=z := by
        by_cases hz:z=x
        · subst z
          obtain ⟨a,ha,hab⟩ := exists_mem_ne h2 b
          exact ⟨a,mem_erase.mpr ⟨hab,(mem_filter.mp ha).1⟩,(mem_filter.mp ha).2⟩
        · obtain ⟨w,hw⟩ := vertical z
          exact ⟨(z,w),mem_erase.mpr ⟨fun e => hz ((congrArg Prod.fst e).trans (mem_filter.mp hbK).2),hw⟩,rfl⟩
      rw [update _ _ _ hbB hb,ih hD',full_top (B.erase b) _ (by rw [card_erase_of_mem hbB]; omega) eraseCol,
        card_insert_of_notMem hb,Nat.cast_add_one]
      ring
  have total := accum K (by rfl)
  have eq : moment B (values c K) 0 0 =
      moment B (fun b => b.2+if x.val≤b.1.val then 1 else 0) 0 0 := by
    simp only [moment,pow_zero,one_mul]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    apply prod_congr rfl
    intro b hb
    by_cases bx:b.1=x
    · simp [values,K,c,bx,hb]
    · have bn:b.1.val≠x.val := fun e => bx (ZMod.val_injective _ e)
      by_cases hlt:x.val<b.1.val
      · simp [values,K,c,bx,hb,show x.val≤b.1.val by omega]
        exact hlt
      · simp [values,K,c,bx,hb,show ¬x.val≤b.1.val by omega]
        omega
  rw [eq,vanish _ (by omega)] at total
  have div : p∣K.card := (ZMod.natCast_eq_zero_iff ..).mp total.symm
  exact le_antisymm cap (Nat.le_of_dvd hk div)

end Erdos142ColumnRigidity
#print axioms Erdos142ColumnRigidity.columns
