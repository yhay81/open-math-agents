import OMAStatements.S_mo_140054
import Mathlib

open OMA.S_mo_140054 Cardinal

private lemma cardinal_sInter_of_indexed {α ι : Type} {l : Filter α} {κ : Cardinal.{0}}
    (h : CardinalInterFilter l κ) (hι : #ι < κ) (S : ι → Set α) (hS : ∀ i, S i ∈ l) :
    ⋂ i, S i ∈ l := by
  have hle : #(Set.range S) ≤ #ι := Cardinal.mk_range_le
  have hmem := h.cardinal_sInter_mem (Set.range S) (hle.trans_lt hι) (by
    rintro _ ⟨i, rfl⟩; exact hS i)
  rwa [Set.sInter_range] at hmem

private lemma mk_iUnion_lt_reg {Y ι : Type} {lam : Cardinal.{0}} (hreg : lam.IsRegular)
    (hι : #ι < lam) (F : ι → Set Y) (hF : ∀ i, #(F i) < lam) :
    #(⋃ i, F i) < lam :=
  (Cardinal.mk_iUnion_le F).trans_lt
    (Cardinal.mul_lt_of_lt hreg.aleph0_le hι
      ((Cardinal.iSup_lt_of_isRegular hreg hι) hF))

theorem OMA.solution : type_of% @OMA.S_mo_140054.main := by
  have hpart2 : ∀ (Y : Type) (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ)) (W : Set Y),
      Represents κ μ A → (∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s) →
      ∃ ν : Measures W, Represents κ ν A := by
    intro Y κ μ A W ⟨hcoh, hcomp, hA⟩ hW
    let incl : ∀ n : ℕ, (Fin n → W) → (Fin n → Y) := fun n f i => (f i).1
    have hincl_inj : ∀ n : ℕ, Function.Injective (incl n) := fun n f g h =>
      funext fun i => Subtype.ext (congr_fun h i)
    let ν : Measures W := fun n s =>
      { sets := {S : Set (Fin n → W) | incl n '' S ∈ μ n s}
        univ_sets := by
          change incl n '' Set.univ ∈ μ n s
          have : incl n '' Set.univ = {f : Fin n → Y | ∀ i, f i ∈ W} := by
            ext f; constructor
            · rintro ⟨g, _, rfl⟩ i; exact (g i).2
            · intro hf; exact ⟨fun i => ⟨f i, hf i⟩, trivial, rfl⟩
          rw [this]; exact hW n s
        sets_of_superset := fun {S T} hS hST =>
          Filter.mem_of_superset hS (Set.image_mono hST)
        inter_sets := fun {S T} hS hT => by
          change incl n '' (S ∩ T) ∈ μ n s
          rw [Set.image_inter (hincl_inj n)]
          exact Filter.inter_mem hS hT
        neBot' := ⟨by
          intro hemp
          have h0 : (∅ : Set (Fin n → W)) ∈ {S : Set (Fin n → W) | incl n '' S ∈ μ n s} := by
            have hbot : (∅ : Set (Fin n → W)) ∈ (⊥ : Filter (Fin n → W)) :=
              Filter.empty_mem_iff_bot.mpr rfl
            rw [← hemp] at hbot
            exact hbot
          change incl n '' ∅ ∈ μ n s at h0
          rw [Set.image_empty] at h0
          exact (μ n s).neBot.ne (Filter.empty_mem_iff_bot.mp h0)⟩
        le_of_le := fun g hg hle S hS => by
          by_contra hnS
          have hcompS : incl n '' Sᶜ ∈ μ n s := by
            have h1 : (incl n '' S)ᶜ ∈ μ n s := by
              by_contra hn
              exact hnS ((μ n s).mem_or_compl_mem (incl n '' S) |>.resolve_right hn)
            refine Filter.mem_of_superset (Filter.inter_mem h1 (hW n s)) ?_
            rintro f ⟨hf1, hf2⟩
            refine ⟨fun i => ⟨f i, hf2 i⟩, ?_, rfl⟩
            intro hin
            exact hf1 ⟨fun i => ⟨f i, hf2 i⟩, hin, rfl⟩
          have hSc_g : Sᶜ ∈ g := hle hcompS
          have hmem : ∅ ∈ g := by
            have h1 : S ∩ Sᶜ ∈ g := Filter.inter_mem hS hSc_g
            simpa [Set.inter_compl_self] using h1
          exact hg.ne (Filter.empty_mem_iff_bot.mp hmem) }
    have hν_coh : Coherent ν := by
      intro m n hmn s
      ext S
      rw [Ultrafilter.mem_map]
      change incl n '' ((fun f : Fin n → W => f ∘ Fin.castLE hmn) ⁻¹' S) ∈ μ n s ↔
        incl m '' S ∈ μ m (s ∘ Fin.castLE hmn)
      rw [← hcoh m n hmn s, Ultrafilter.mem_map]
      constructor
      · intro hT
        refine Filter.mem_of_superset hT ?_
        rintro _ ⟨g, hgS, rfl⟩
        exact ⟨g ∘ Fin.castLE hmn, hgS, rfl⟩
      · intro hS
        refine Filter.mem_of_superset (Filter.inter_mem hS (hW n s)) ?_
        rintro f ⟨hf1, hf2⟩
        obtain ⟨g, hgS, hg_eq⟩ := hf1
        refine ⟨fun i => ⟨f i, hf2 i⟩, ?_, rfl⟩
        change (fun i => ⟨f (Fin.castLE hmn i), hf2 _⟩) ∈ S
        have heq : (fun i : Fin m => (⟨f (Fin.castLE hmn i), hf2 _⟩ : W)) = g :=
          funext fun i => Subtype.ext (congr_fun hg_eq i).symm
        rwa [heq]
    have hν_comp : ∀ n s, CardinalInterFilter (ν n s : Filter (Fin n → W)) κ := by
      intro n s
      refine ⟨fun S hS hmem => ?_⟩
      change incl n '' (⋂₀ S) ∈ μ n s
      by_cases hne : S.Nonempty
      · have heq : incl n '' (⋂₀ S) = ⋂₀ ((Set.image (incl n)) '' S) := by
          ext f; constructor
          · rintro ⟨g, hg, rfl⟩
            rintro _ ⟨T, hT, rfl⟩
            exact ⟨g, hg T hT, rfl⟩
          · intro hf
            obtain ⟨T₀, hT₀⟩ := hne
            obtain ⟨g, _, hg_eq⟩ := hf (incl n '' T₀) ⟨T₀, hT₀, rfl⟩
            refine ⟨g, fun T hT => ?_, hg_eq⟩
            obtain ⟨g', hg'T, hg'_eq⟩ := hf (incl n '' T) ⟨T, hT, rfl⟩
            have hgg' : g = g' := hincl_inj n (hg_eq.trans hg'_eq.symm)
            rwa [hgg']
        rw [heq]
        refine (hcomp n s).cardinal_sInter_mem _ (Cardinal.mk_image_le.trans_lt hS) ?_
        rintro _ ⟨T, hT, rfl⟩
        exact hmem T hT
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sInter_empty]
        exact (ν n s).univ_sets
    have hν_A : A = {x | TowerComplete ν x} := by
      rw [hA]; ext x; constructor
      · intro hx Z hZ
        obtain ⟨f, hf⟩ := hx (fun n => incl n '' Z n) hZ
        have hfW : ∀ i : ℕ, f i ∈ W := by
          intro i
          obtain ⟨g, _, hg⟩ := hf (i + 1)
          have h := congr_fun hg ⟨i, Nat.lt_succ_self i⟩
          exact h ▸ (g ⟨i, Nat.lt_succ_self i⟩).2
        refine ⟨fun i => ⟨f i, hfW i⟩, fun n => ?_⟩
        obtain ⟨g, hgZ, hg_eq⟩ := hf n
        have heq : (fun i : Fin n => (⟨f i, hfW i⟩ : W)) = g :=
          funext fun i => Subtype.ext (congr_fun hg_eq i).symm
        rwa [heq]
      · intro hx Z hZ
        let Z' : ∀ n : ℕ, Set (Fin n → W) := fun n => incl n ⁻¹' Z n
        have hZ' : ∀ n, Z' n ∈ ν n (fun i => x i) := by
          intro n
          change incl n '' (incl n ⁻¹' Z n) ∈ μ n (fun i => x i)
          refine Filter.mem_of_superset (Filter.inter_mem (hZ n) (hW n (fun i => x i))) ?_
          rintro f ⟨hfZ, hfW⟩
          exact ⟨fun i => ⟨f i, hfW i⟩, hfZ, rfl⟩
        obtain ⟨f, hf⟩ := hx Z' hZ'
        exact ⟨fun i => (f i).1, fun n => hf n⟩
    exact ⟨ν, hν_coh, hν_comp, hν_A⟩
  refine ⟨?_, hpart2, ?_, ?_⟩
  · intro Y κ μ A ⟨hcoh, hcomp, hA⟩ hcont
    classical
    have hwit : ∀ x : {x : ℕ → ℕ // x ∉ A},
        ∃ W : ∀ n : ℕ, Set (Fin n → Y),
          (∀ n, W n ∈ μ n (fun i => x.1 i)) ∧ ∀ f : ℕ → Y, ∃ n, (fun i : Fin n => f i) ∉ W n := by
      rintro ⟨x, hx⟩
      rw [hA] at hx
      change ¬ TowerComplete μ x at hx
      unfold TowerComplete at hx
      push_neg at hx
      exact hx
    choose W hW_mem hW_bad using hwit
    let Z : ∀ n : ℕ, (Fin n → ℕ) → Set (Fin n → Y) := fun n s =>
      ⋂ x : {x : {x : ℕ → ℕ // x ∉ A} // ∀ i : Fin n, x.1 i = s i},
        W x.1 n
    have hZ_mem : ∀ n s, Z n s ∈ μ n s := by
      intro n s
      have hcard_lt : Cardinal.mk {x : {x : ℕ → ℕ // x ∉ A} // ∀ i : Fin n, x.1 i = s i} < κ := by
        have hle1 : Cardinal.mk {x : {x : ℕ → ℕ // x ∉ A} // ∀ i : Fin n, x.1 i = s i} ≤
            Cardinal.mk (ℕ → ℕ) :=
          Cardinal.mk_le_of_injective (f := fun x => x.1.1) fun a b h =>
            Subtype.ext (Subtype.ext h)
        have hnat : Cardinal.mk (ℕ → ℕ) = continuum := by
          rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, ← Cardinal.two_power_aleph0]
          exact le_antisymm
            (by
              have h1 : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor ℵ₀).le
              calc ℵ₀ ^ ℵ₀ ≤ (2 ^ ℵ₀) ^ ℵ₀ := Cardinal.power_le_power_right h1
                _ = 2 ^ (ℵ₀ * ℵ₀) := by rw [← Cardinal.power_mul]
                _ = 2 ^ ℵ₀ := by rw [Cardinal.aleph0_mul_aleph0])
            (Cardinal.power_le_power_right (by norm_num : (2 : Cardinal.{0}) ≤ ℵ₀))
        rw [hnat] at hle1
        exact hle1.trans_lt hcont
      refine cardinal_sInter_of_indexed (hcomp n s) hcard_lt _ fun x => ?_
      have heq : (fun i : Fin n => x.1.1 (i : ℕ)) = s := funext x.2
      have hmem := hW_mem x.1 n
      rwa [heq] at hmem
    refine ⟨Z, hZ_mem, fun x => ?_⟩
    constructor
    · intro hx
      rw [hA] at hx
      exact hx (fun n => Z n (fun i => x i)) (fun n => hZ_mem n (fun i => x i))
    · rintro ⟨f, hf⟩
      by_contra hx
      obtain ⟨n, hn⟩ := hW_bad ⟨x, hx⟩ f
      apply hn
      exact Set.mem_iInter.mp (hf n) ⟨⟨x, hx⟩, fun _ => rfl⟩
  · intro κ lam A hreg hlam
    constructor
    · rintro ⟨Y, μ, hY, hFin, hrep⟩
      exact ⟨Y, μ, hrep, fun n s => ⟨Set.univ, Filter.univ_mem, by simpa using hFin n⟩⟩
    · rintro ⟨Y, μ, hrep, hsmall⟩
      choose E hE_mem hE_lt using hsmall
      let W : Set Y := ⋃ (n : ℕ) (s : Fin n → ℕ) (f : E n s) (i : Fin n), {f.1 i}
      have hW_lt : Cardinal.mk W < lam := by
        have hstep1 : ∀ (n : ℕ) (s : Fin n → ℕ),
            #(⋃ (f : E n s) (i : Fin n), ({f.1 i} : Set Y)) < lam := by
          intro n s
          refine mk_iUnion_lt_reg hreg (hE_lt n s) _ fun f => ?_
          have hfin : #(Fin n) < lam := by
            rw [Cardinal.mk_fintype, Fintype.card_fin]
            exact (Cardinal.nat_lt_aleph0 n).trans hlam
          exact mk_iUnion_lt_reg hreg hfin _ fun _ => by
            rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans hlam
        have hstep2 : ∀ n : ℕ,
            #(⋃ (s : Fin n → ℕ) (f : E n s) (i : Fin n), ({f.1 i} : Set Y)) < lam := by
          intro n
          have hcnt : #(Fin n → ℕ) < lam := by
            have hle : #(Fin n → ℕ) ≤ ℵ₀ := by
              have h1 : ∀ k : ℕ, #(Fin k → ℕ) ≤ ℵ₀ := fun k => by
                induction k with
                | zero =>
                  have heqv0 : (Fin 0 → ℕ) ≃ Unit := Equiv.equivPUnit _
                  rw [Cardinal.mk_congr heqv0]; simp
                | succ k ih =>
                  have heqv : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
                    Fin.consEquiv (fun _ => ℕ) |>.symm
                  rw [Cardinal.mk_congr heqv, Cardinal.mk_prod, Cardinal.mk_nat]
                  simp only [Cardinal.lift_id]
                  exact (mul_le_mul' le_rfl ih).trans_eq (Cardinal.aleph0_mul_aleph0)
              exact h1 n
            exact hle.trans_lt hlam
          exact mk_iUnion_lt_reg hreg hcnt _ (hstep1 n)
        have hnat : #ℕ < lam := by rw [Cardinal.mk_nat]; exact hlam
        exact mk_iUnion_lt_reg hreg hnat _ hstep2
      have hFinW : ∀ n : ℕ, #(Fin n → W) < lam := by
        intro n
        induction n with
        | zero =>
          have heqv0 : (Fin 0 → W) ≃ Unit := Equiv.equivPUnit _
          rw [Cardinal.mk_congr heqv0]; simp [Cardinal.one_lt_aleph0.trans hlam]
        | succ n ih =>
          have heqv : (Fin (n + 1) → W) ≃ W × (Fin n → W) :=
            Fin.consEquiv (fun _ => W) |>.symm
          rw [Cardinal.mk_congr heqv, Cardinal.mk_prod]
          simp only [Cardinal.lift_id]
          exact Cardinal.mul_lt_of_lt hreg.aleph0_le hW_lt ih
      have hW_mem : ∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s := by
        intro n s
        refine Filter.mem_of_superset (hE_mem n s) ?_
        intro f hf i
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨s,
          Set.mem_iUnion.mpr ⟨⟨f, hf⟩, Set.mem_iUnion.mpr ⟨i, rfl⟩⟩⟩⟩
      obtain ⟨ν, hν⟩ := hpart2 Y κ μ A W hrep hW_mem
      exact ⟨W, ν, hW_lt, hFinW, hν⟩
  · intro X κ u hcomp hnonp E hE
    by_contra hlt
    push_neg at hlt
    have hcompl : (⋂ y : E, ({y.1}ᶜ : Set X)) ∈ u :=
      cardinal_sInter_of_indexed hcomp hlt (fun y => ({y.1}ᶜ : Set X)) fun y =>
        (u.mem_or_compl_mem {y.1}).resolve_left (hnonp y.1)
    have hsub : E ∩ (⋂ y : E, ({y.1}ᶜ : Set X)) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, h⟩
      exact h ⟨x, hx⟩ rfl
    have hemp : (∅ : Set X) ∈ u := hsub ▸ Filter.inter_mem hE hcompl
    exact u.neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
