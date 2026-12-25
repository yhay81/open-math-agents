import OMAStatements.S_mo_476305
import Mathlib

open OMA.S_mo_476305

namespace OMA.P_mo_476305

universe v

open Classical in
private lemma ptMul_apply {U : Type v} (a b : U →₀ ℂ) (x : U) :
    ptMul a b x = a x * b x := by
  unfold ptMul Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  by_cases hx : x ∈ a.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro h; exact absurd hx h
  · rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
    refine Finset.sum_eq_zero (fun y hy => ?_)
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    simp [hyx]

private lemma ptStar_apply {U : Type v} (a : U →₀ ℂ) (x : U) :
    ptStar a x = star (a x) := rfl

open Classical in
private lemma betaMap_apply_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (b : U →₀ ℂ) {g : G} (hg : g ∈ s.carrier) :
    betaMap dg s b (dg.r g) = b (dg.d g) := by
  unfold betaMap Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  by_cases hd : dg.d g ∈ b.support
  · rw [Finset.sum_eq_single (dg.d g)]
    · dsimp only
      have hex : ∃ g' ∈ s.carrier, dg.d g' = dg.d g := ⟨g, hg, rfl⟩
      rw [dif_pos hex]
      have hch : hex.choose = g := s.inj_d hex.choose_spec.1 hg hex.choose_spec.2
      rw [hch, Finsupp.single_eq_same]
    · intro y _ hy
      dsimp only
      split_ifs with hex
      · have hne : dg.r hex.choose ≠ dg.r g := fun hr =>
          hy (by rw [← hex.choose_spec.2, s.inj_r hex.choose_spec.1 hg hr])
        rw [Finsupp.single_eq_of_ne hne.symm]
      · simp
    · intro h; exact absurd hd h
  · rw [Finsupp.notMem_support_iff.mp hd]
    refine Finset.sum_eq_zero (fun y hy => ?_)
    dsimp only
    have hne_y : y ≠ dg.d g := fun h => hd (h ▸ hy)
    split_ifs with hex
    · have hne : dg.r hex.choose ≠ dg.r g := fun hr =>
        hne_y (by rw [← hex.choose_spec.2, s.inj_r hex.choose_spec.1 hg hr])
      rw [Finsupp.single_eq_of_ne hne.symm]
    · simp

open Classical in
private lemma betaMap_apply_not_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (b : U →₀ ℂ) {x : U} (hx : x ∉ dg.r '' s.carrier) :
    betaMap dg s b x = 0 := by
  unfold betaMap Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  dsimp only
  split_ifs with hex
  · have hne : dg.r hex.choose ≠ x := fun hr => hx ⟨hex.choose, hex.choose_spec.1, hr⟩
    rw [Finsupp.single_eq_of_ne hne.symm]
  · simp

private lemma betaMap_binv_apply_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (a : U →₀ ℂ) {g : G} (hg : g ∈ s.carrier) :
    betaMap dg (binv dg s) a (dg.d g) = a (dg.r g) := by
  have h1 := betaMap_apply_mem dg (binv dg s) a (g := dg.inv g) ⟨g, hg, rfl⟩
  simpa [dg.r_inv, dg.d_inv] using h1

private lemma mu_apply_mem {G U : Type v} (dg : DGroupoid G U) (s t : Bisection dg)
    (a b : U →₀ ℂ) {g : G} (hg : g ∈ s.carrier) :
    mu dg s t a b (dg.r g) = a (dg.r g) * b (dg.d g) := by
  unfold mu
  rw [betaMap_apply_mem dg s _ hg, ptMul_apply, betaMap_binv_apply_mem dg s a hg]

private lemma mu_apply_not_mem {G U : Type v} (dg : DGroupoid G U) (s t : Bisection dg)
    (a b : U →₀ ℂ) {x : U} (hx : x ∉ dg.r '' s.carrier) :
    mu dg s t a b x = 0 := by
  unfold mu
  exact betaMap_apply_not_mem dg s _ hx

private lemma twistRight_apply_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (a c : U →₀ ℂ) {g : G} (hg : g ∈ s.carrier) :
    twistRight dg s a c (dg.r g) = a (dg.r g) * c (dg.d g) := by
  unfold twistRight
  rw [betaMap_apply_mem dg s _ hg, ptMul_apply, betaMap_binv_apply_mem dg s a hg]

private lemma twistRight_apply_not_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (a c : U →₀ ℂ) {x : U} (hx : x ∉ dg.r '' s.carrier) :
    twistRight dg s a c x = 0 := by
  unfold twistRight
  exact betaMap_apply_not_mem dg s _ hx

open Classical in
private lemma embed_apply_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (a : U →₀ ℂ) {g : G} (hg : g ∈ s.carrier) :
    embed dg s a g = a (dg.r g) := by
  unfold embed Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  by_cases hr : dg.r g ∈ a.support
  · rw [Finset.sum_eq_single (dg.r g)]
    · dsimp only
      have hex : ∃ g' ∈ s.carrier, dg.r g' = dg.r g := ⟨g, hg, rfl⟩
      rw [dif_pos hex]
      have hch : hex.choose = g := s.inj_r hex.choose_spec.1 hg hex.choose_spec.2
      rw [hch, Finsupp.single_eq_same]
    · intro x _ hx
      dsimp only
      split_ifs with hex
      · have hne : hex.choose ≠ g := fun h => hx (by rw [← hex.choose_spec.2, h])
        rw [Finsupp.single_eq_of_ne hne.symm]
      · simp
    · intro h; exact absurd hr h
  · rw [Finsupp.notMem_support_iff.mp hr]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    dsimp only
    have hne_x : x ≠ dg.r g := fun h => hr (h ▸ hx)
    split_ifs with hex
    · have hne : hex.choose ≠ g := fun h => hne_x (by rw [← hex.choose_spec.2, h])
      rw [Finsupp.single_eq_of_ne hne.symm]
    · simp

open Classical in
private lemma embed_apply_not_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    (a : U →₀ ℂ) {g : G} (hg : g ∉ s.carrier) :
    embed dg s a g = 0 := by
  unfold embed Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  dsimp only
  split_ifs with hex
  · have hne : hex.choose ≠ g := fun h => hg (h ▸ hex.choose_spec.1)
    rw [Finsupp.single_eq_of_ne hne.symm]
  · simp

open Classical in
private lemma embed_single_mem {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg)
    {g : G} (hg : g ∈ s.carrier) (c : ℂ) :
    embed dg s (Finsupp.single (dg.r g) c) = Finsupp.single g c := by
  ext k
  by_cases hk : k = g
  · subst hk
    rw [embed_apply_mem dg s _ hg, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hk]
    by_cases hks : k ∈ s.carrier
    · rw [embed_apply_mem dg s _ hks]
      have hne : dg.r k ≠ dg.r g := fun hr => hk (s.inj_r hks hg hr)
      rw [Finsupp.single_eq_of_ne hne]
    · rw [embed_apply_not_mem dg s _ hks]

open Classical in
private lemma convMul_apply {G U : Type v} (dg : DGroupoid G U) (f₁ f₂ : G →₀ ℂ) (k : G) :
    convMul dg f₁ f₂ k =
      ∑ g ∈ f₁.support, ∑ h ∈ f₂.support,
        if dg.d g = dg.r h ∧ dg.mul g h = k then f₁ g * f₂ h else 0 := by
  unfold convMul Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  dsimp only
  by_cases hd : dg.d g = dg.r h
  · rw [if_pos hd]
    by_cases hk : dg.mul g h = k
    · subst hk; simp [hd]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk), if_neg (by tauto)]
  · rw [if_neg hd, Finsupp.zero_apply, if_neg (by tauto)]

open Classical in
private lemma convStar_apply {G U : Type v} (dg : DGroupoid G U) (f : G →₀ ℂ) (k : G) :
    convStar dg f k = star (f (dg.inv k)) := by
  unfold convStar Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  by_cases hk : dg.inv k ∈ f.support
  · rw [Finset.sum_eq_single (dg.inv k)]
    · dsimp only; rw [dg.inv_inv, Finsupp.single_eq_same]
    · intro g _ hg
      dsimp only
      have hne : dg.inv g ≠ k := fun h => hg (by rw [← h, dg.inv_inv])
      rw [Finsupp.single_eq_of_ne hne.symm]
    · intro h; exact absurd hk h
  · rw [Finsupp.notMem_support_iff.mp hk, star_zero]
    refine Finset.sum_eq_zero (fun g hg => ?_)
    dsimp only
    have hne : dg.inv g ≠ k := fun h => hk (by rw [← h, dg.inv_inv]; exact hg)
    rw [Finsupp.single_eq_of_ne hne.symm]

open Classical in
private lemma condExp_apply {G U : Type v} (dg : DGroupoid G U) (f : G →₀ ℂ) (x : U) :
    condExp dg f x = f (dg.unit x) := by
  unfold condExp Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  by_cases hx : dg.unit x ∈ f.support
  · rw [Finset.sum_eq_single (dg.unit x)]
    · dsimp only; rw [dg.r_unit, if_pos rfl, Finsupp.single_eq_same]
    · intro g _ hg
      dsimp only
      split_ifs with hgu
      · have hne : dg.r g ≠ x := fun hr => hg (by rw [hgu, hr])
        rw [Finsupp.single_eq_of_ne hne.symm]
      · simp
    · intro h; exact absurd hx h
  · rw [Finsupp.notMem_support_iff.mp hx]
    refine Finset.sum_eq_zero (fun g hg => ?_)
    dsimp only
    split_ifs with hgu
    · have hne : dg.r g ≠ x := fun hr => hx (by rw [← hr, ← hgu]; exact hg)
      rw [Finsupp.single_eq_of_ne hne.symm]
    · simp

private lemma bmul_bunit_inv_r {G U : Type v} (dg : DGroupoid G U) (s : Bisection dg) :
    (bmul dg (bmul dg s (binv dg s)) s).carrier = s.carrier ∧
    (bmul dg s (binv dg s)).carrier ⊆ (bunit dg).carrier := by
  constructor
  · ext k
    constructor
    · rintro ⟨u, ⟨g, hg, g', ⟨h, hh, rfl⟩, hdg, rfl⟩, l, hl, hdu, rfl⟩
      rw [dg.r_inv] at hdg
      have hgh : h = g := s.inj_d hh hg hdg.symm
      rw [hgh, dg.mul_inv] at hdu ⊢
      rw [dg.d_unit] at hdu
      have hlg : l = g := s.inj_r hl hg hdu.symm
      rw [hlg, dg.unit_mul g]
      exact hg
    · intro hk
      refine ⟨dg.unit (dg.r k), ⟨k, hk, dg.inv k, ⟨k, hk, rfl⟩, by rw [dg.r_inv], dg.mul_inv k⟩,
              k, hk, by rw [dg.d_unit], dg.unit_mul k⟩
  · rintro k ⟨g, hg, _, ⟨h, hh, rfl⟩, hdg, rfl⟩
    rw [dg.r_inv] at hdg
    have hgh : h = g := s.inj_d hh hg hdg.symm
    rw [hgh]
    exact ⟨dg.r g, (dg.mul_inv g).symm⟩

private lemma crossEval_single {G U : Type v} (dg : DGroupoid G U) (S : Set (Bisection dg))
    (s : ↥S) (a : U →₀ ℂ) :
    crossEval dg S (Finsupp.single s a) = embed dg s.1 a := by
  change (Finsupp.single s a).sum (fun t b => embed dg t.1 b) = embed dg s.1 a
  rw [Finsupp.sum_single_index (by simp [embed])]

end OMA.P_mo_476305

open OMA.P_mo_476305

theorem OMA.solution : type_of% @OMA.S_mo_476305.main := by
  classical
  intro G U dg
  refine ⟨bmul_bunit_inv_r dg, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 2: Fell bundle bimodule properties
    intro s t a b c _ha
    refine ⟨?_, ?_, ?_⟩
    · ext x
      by_cases hx : x ∈ dg.r '' s.carrier
      · rcases hx with ⟨g, hg, rfl⟩
        rw [mu_apply_mem dg s t _ _ hg, ptMul_apply, ptMul_apply, mu_apply_mem dg s t _ _ hg, mul_assoc]
      · rw [mu_apply_not_mem dg s t _ _ hx, ptMul_apply, mu_apply_not_mem dg s t _ _ hx, mul_zero]
    · ext x
      by_cases hx : x ∈ dg.r '' s.carrier
      · rcases hx with ⟨g, hg, rfl⟩
        rw [mu_apply_mem dg s t _ _ hg, twistRight_apply_mem dg s _ _ hg,
            mu_apply_mem dg s t _ _ hg, ptMul_apply, mul_assoc]
      · rw [mu_apply_not_mem dg s t _ _ hx, mu_apply_not_mem dg s t _ _ hx]
    · ext x
      by_cases hst : x ∈ dg.r '' (bmul dg s t).carrier
      · rcases hst with ⟨k, ⟨g, hg, h, hh, hdg, rfl⟩, rfl⟩
        have hrg : dg.r (dg.mul g h) = dg.r g := dg.r_mul hdg
        rw [hrg, mu_apply_mem dg s t _ _ hg, hdg, twistRight_apply_mem dg t _ _ hh,
            ← hrg, twistRight_apply_mem dg (bmul dg s t) _ _ ⟨g, hg, h, hh, hdg, rfl⟩,
            hrg, mu_apply_mem dg s t _ _ hg, dg.d_mul hdg, hdg, mul_assoc]
      · rw [twistRight_apply_not_mem dg (bmul dg s t) _ _ hst]
        by_cases hs : x ∈ dg.r '' s.carrier
        · rcases hs with ⟨g, hg, rfl⟩
          rw [mu_apply_mem dg s t _ _ hg]
          have hnt : dg.d g ∉ dg.r '' t.carrier := by
            rintro ⟨h, hh, hdh⟩
            exact hst ⟨dg.mul g h, ⟨g, hg, h, hh, hdh.symm, rfl⟩, dg.r_mul hdh.symm⟩
          rw [twistRight_apply_not_mem dg t _ _ hnt, mul_zero]
        · rw [mu_apply_not_mem dg s t _ _ hs]
  · -- Part 3: untwisted action counterexample on pairGpd
    dsimp only
    intro heq
    have h0 := congrArg (fun f : ULift (Fin 2) →₀ ℂ => f (ULift.up 0)) heq
    let s01 := singletonBis pairGpd (ULift.up ((0 : Fin 2), (1 : Fin 2)))
    let t10 := singletonBis pairGpd (ULift.up ((1 : Fin 2), (0 : Fin 2)))
    have hs : ULift.up ((0 : Fin 2), (1 : Fin 2)) ∈ s01.carrier := rfl
    have hlhs : mu pairGpd s01 t10
        (ptMul (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ))
               (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ)))
        (Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℂ)) (ULift.up 0) = 1 := by
      have := mu_apply_mem pairGpd s01 t10
        (ptMul (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ))
               (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ)))
        (Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℂ)) hs
      simpa [pairGpd, ptMul_apply] using this
    have hrhs : mu pairGpd s01 t10
        (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ))
        (ptMul (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ))
               (Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℂ))) (ULift.up 0) = 0 := by
      have := mu_apply_mem pairGpd s01 t10
        (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ))
        (ptMul (Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ))
               (Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℂ))) hs
      simpa [pairGpd, ptMul_apply] using this
    rw [hlhs, hrhs] at h0
    exact one_ne_zero h0
  · -- Part 4: embed intertwines mu with convMul and betaMap∘ptStar with convStar
    intro s t a b
    constructor
    · ext k
      rw [convMul_apply]
      by_cases hk : k ∈ (bmul dg s t).carrier
      · rcases hk with ⟨g₀, hg₀, h₀, hh₀, hd₀, rfl⟩
        rw [embed_apply_mem dg (bmul dg s t) _ ⟨g₀, hg₀, h₀, hh₀, hd₀, rfl⟩,
            dg.r_mul hd₀, mu_apply_mem dg s t _ _ hg₀]
        by_cases hg0s : g₀ ∈ (embed dg s a).support
        · rw [Finset.sum_eq_single g₀]
          · by_cases hh0s : h₀ ∈ (embed dg t b).support
            · rw [Finset.sum_eq_single h₀]
              · rw [if_pos ⟨hd₀, rfl⟩, embed_apply_mem dg s a hg₀, embed_apply_mem dg t b hh₀, hd₀]
              · intro h hh hne
                split_ifs with hcond
                · exfalso
                  have hhs : h ∈ t.carrier := by
                    by_contra hnt
                    exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg t b hnt)
                  exact hne (t.inj_r hhs hh₀ (hcond.1.symm.trans hd₀))
                · rfl
              · intro h; exact absurd hh0s h
            · have hb0 : b (dg.d g₀) = 0 := by
                have := Finsupp.notMem_support_iff.mp hh0s
                rwa [embed_apply_mem dg t b hh₀, ← hd₀] at this
              rw [hb0, mul_zero]
              refine Finset.sum_eq_zero (fun h hh => ?_)
              split_ifs with hcond
              · exfalso
                have hhs : h ∈ t.carrier := by
                  by_contra hnt
                  exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg t b hnt)
                exact hh0s ((t.inj_r hhs hh₀ (hcond.1.symm.trans hd₀)) ▸ hh)
              · rfl
          · intro g hg hne
            refine Finset.sum_eq_zero (fun h _ => ?_)
            split_ifs with hcond
            · exfalso
              have hgs : g ∈ s.carrier := by
                by_contra hns
                exact Finsupp.mem_support_iff.mp hg (embed_apply_not_mem dg s a hns)
              have hrg : dg.r g = dg.r g₀ := by
                rw [← dg.r_mul hcond.1, hcond.2, dg.r_mul hd₀]
              exact hne (s.inj_r hgs hg₀ hrg)
            · rfl
          · intro h; exact absurd hg0s h
        · have ha0 : a (dg.r g₀) = 0 := by
            rw [← embed_apply_mem dg s a hg₀]
            exact Finsupp.notMem_support_iff.mp hg0s
          rw [ha0, zero_mul]
          refine Finset.sum_eq_zero (fun g hg => Finset.sum_eq_zero (fun h _ => ?_))
          split_ifs with hcond
          · exfalso
            have hgs : g ∈ s.carrier := by
              by_contra hns
              exact Finsupp.mem_support_iff.mp hg (embed_apply_not_mem dg s a hns)
            have hrg : dg.r g = dg.r g₀ := by
              rw [← dg.r_mul hcond.1, hcond.2, dg.r_mul hd₀]
            exact hg0s ((s.inj_r hgs hg₀ hrg) ▸ hg)
          · rfl
      · rw [embed_apply_not_mem dg (bmul dg s t) _ hk]
        refine Finset.sum_eq_zero (fun g hg => Finset.sum_eq_zero (fun h hh => ?_))
        split_ifs with hcond
        · exfalso
          have hgs : g ∈ s.carrier := by
            by_contra hns
            exact Finsupp.mem_support_iff.mp hg (embed_apply_not_mem dg s a hns)
          have hhs : h ∈ t.carrier := by
            by_contra hnt
            exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg t b hnt)
          exact hk ⟨g, hgs, h, hhs, hcond.1, hcond.2⟩
        · rfl
    · ext k
      rw [convStar_apply]
      by_cases hk : k ∈ (binv dg s).carrier
      · rcases hk with ⟨g, hg, rfl⟩
        rw [dg.inv_inv, embed_apply_mem dg s a hg,
            embed_apply_mem dg (binv dg s) _ ⟨g, hg, rfl⟩,
            dg.r_inv, betaMap_binv_apply_mem dg s _ hg, ptStar_apply]
      · have hnot : dg.inv k ∉ s.carrier := fun hs => hk ⟨dg.inv k, hs, dg.inv_inv k⟩
        rw [embed_apply_not_mem dg s a hnot, star_zero,
            embed_apply_not_mem dg (binv dg s) _ hk]
  · -- Part 5: Paterson germ quotient bijection
    intro S hcov
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨s, t, x, ⟨g, ⟨hgs, hgt⟩, rfl⟩, rfl⟩
        have hmem_s : Finsupp.single s (Finsupp.single (dg.r g) (1 : ℂ)) ∈ supportedSub dg S := by
          intro u hu y hy
          have hus : u = s := by
            by_contra hne
            exact Finsupp.mem_support_iff.mp hu (Finsupp.single_eq_of_ne hne)
          subst hus
          rw [Finsupp.single_eq_same] at hy
          have hyx : y = dg.r g := by
            by_contra hne
            exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne hne)
          exact ⟨g, hgs, hyx.symm⟩
        have hmem_t : Finsupp.single t (Finsupp.single (dg.r g) (1 : ℂ)) ∈ supportedSub dg S := by
          intro u hu y hy
          have hut : u = t := by
            by_contra hne
            exact Finsupp.mem_support_iff.mp hu (Finsupp.single_eq_of_ne hne)
          subst hut
          rw [Finsupp.single_eq_same] at hy
          have hyx : y = dg.r g := by
            by_contra hne
            exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne hne)
          exact ⟨g, hgt, hyx.symm⟩
        have hsub : Finsupp.single s (Finsupp.single (dg.r g) (1 : ℂ)) -
              Finsupp.single t (Finsupp.single (dg.r g) (1 : ℂ)) =
            Finsupp.single s (Finsupp.single (dg.r g) (1 : ℂ)) +
              (-1 : ℂ) • Finsupp.single t (Finsupp.single (dg.r g) (1 : ℂ)) := by
          ext u y; simp [sub_eq_add_neg]
        constructor
        · rw [hsub]
          exact (supportedSub dg S).add_mem hmem_s ((supportedSub dg S).smul_mem (-1 : ℂ) hmem_t)
        · rw [hsub, map_add, map_smul, crossEval_single, crossEval_single,
              embed_single_mem dg s.1 hgs, embed_single_mem dg t.1 hgt, neg_one_smul, add_neg_cancel]
      · exact ⟨(supportedSub dg S).zero_mem, map_zero _⟩
      · rintro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        exact ⟨(supportedSub dg S).add_mem hx1 hy1, by rw [map_add, hx2, hy2, add_zero]⟩
      · rintro c x _ ⟨hx1, hx2⟩
        exact ⟨(supportedSub dg S).smul_mem c hx1, by rw [map_smul, hx2, smul_zero]⟩
    · intro p hp hker
      let pick : G → ↥S := fun g => ⟨(hcov.cover g).choose, (hcov.cover g).choose_spec.1⟩
      have hpick : ∀ g : G, g ∈ (pick g).1.carrier := fun g => (hcov.cover g).choose_spec.2
      let proj : (↥S →₀ (U →₀ ℂ)) → (↥S →₀ (U →₀ ℂ)) := fun q =>
        q.sum (fun s a => a.sum (fun x c =>
          if h : ∃ g ∈ s.1.carrier, dg.r g = x then
            c • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
          else 0))
      have hdiff_single : ∀ (s : ↥S) (a : U →₀ ℂ), a ∈ bIdeal dg s.1 →
          Finsupp.single s a -
            a.sum (fun x c =>
              if h : ∃ g ∈ s.1.carrier, dg.r g = x then
                c • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
              else 0) ∈ germSub dg S := by
        intro s a ha
        have ha_eq : Finsupp.single s a =
            a.sum (fun x c => c • Finsupp.single s (Finsupp.single x (1 : ℂ))) := by
          ext t x
          unfold Finsupp.sum
          rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          by_cases hts : t = s
          · subst hts
            rw [Finsupp.single_eq_same]
            by_cases hx : x ∈ a.support
            · rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [hy]
              · intro h; exact absurd hx h
            · rw [Finsupp.notMem_support_iff.mp hx]
              symm
              refine Finset.sum_eq_zero (fun y hy => ?_)
              have hyx : y ≠ x := fun h => hx (h ▸ hy)
              simp [hyx]
          · rw [Finsupp.single_eq_of_ne hts]
            change (0 : ℂ) = _
            symm
            refine Finset.sum_eq_zero (fun y _ => ?_)
            simp [Finsupp.single_eq_of_ne hts]
        have hstep : (∑ x ∈ a.support, a x • Finsupp.single s (Finsupp.single x (1 : ℂ))) -
            (∑ x ∈ a.support,
              if h : ∃ g ∈ s.1.carrier, dg.r g = x then
                a x • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
              else 0) ∈ germSub dg S := by
          have hsub_s : (∑ x ∈ a.support, a x • Finsupp.single s (Finsupp.single x (1 : ℂ))) -
              (∑ x ∈ a.support,
                if h : ∃ g ∈ s.1.carrier, dg.r g = x then
                  a x • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
                else 0) =
            ∑ x ∈ a.support, (a x • Finsupp.single s (Finsupp.single x (1 : ℂ)) -
                if h : ∃ g ∈ s.1.carrier, dg.r g = x then
                  a x • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
                else 0) := by
            ext t y
            simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply]
            rw [← Finset.sum_sub_distrib]
          rw [hsub_s]
          refine Submodule.sum_mem (germSub dg S) (fun x hx => ?_)
          have hex : ∃ g ∈ s.1.carrier, dg.r g = x := ha x hx
          rw [dif_pos hex, hex.choose_spec.2,
              show a x • Finsupp.single s (Finsupp.single x (1 : ℂ)) -
                a x • Finsupp.single (pick hex.choose) (Finsupp.single x (1 : ℂ)) =
              a x • (Finsupp.single s (Finsupp.single x (1 : ℂ)) -
                Finsupp.single (pick hex.choose) (Finsupp.single x (1 : ℂ))) from by
                ext t y
                simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
                ring]
          refine Submodule.smul_mem (germSub dg S) (a x) (Submodule.subset_span ?_)
          exact ⟨s, pick hex.choose, x,
            ⟨hex.choose, ⟨hex.choose_spec.1, hpick hex.choose⟩, hex.choose_spec.2⟩, rfl⟩
        rw [ha_eq]
        exact hstep
      have hdiff_p : p - proj p ∈ germSub dg S := by
        have hsub_p : p - proj p = ∑ s ∈ p.support, (Finsupp.single s (p s) -
            (p s).sum (fun x c =>
              if h : ∃ g ∈ s.1.carrier, dg.r g = x then
                c • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
              else 0)) := by
          have hp_eq : p = ∑ s ∈ p.support, Finsupp.single s (p s) := (Finsupp.sum_single p).symm
          ext t y
          rw [Finsupp.sub_apply, Finsupp.sub_apply,
              show p t y = (∑ s ∈ p.support, Finsupp.single s (p s)) t y from by rw [← hp_eq]]
          change (∑ s ∈ p.support, Finsupp.single s (p s)) t y -
            (∑ s ∈ p.support, (p s).sum (fun x c =>
              if h : ∃ g ∈ s.1.carrier, dg.r g = x then
                c • Finsupp.single (pick h.choose) (Finsupp.single (dg.r h.choose) (1 : ℂ))
              else 0)) t y = _
          simp only [Finsupp.finsetSum_apply, Finsupp.sub_apply]
          rw [← Finset.sum_sub_distrib]
        rw [hsub_p]
        refine Submodule.sum_mem (germSub dg S) (fun s hs => hdiff_single s (p s) (hp s hs))
      have hproj_zero : proj p = 0 := by
        have hrepr : proj p = (crossEval dg S p).sum (fun g c =>
            c • Finsupp.single (pick g) (Finsupp.single (dg.r g) (1 : ℂ))) := by
          let Φ : (G →₀ ℂ) →ₗ[ℂ] (↥S →₀ (U →₀ ℂ)) :=
            Finsupp.lsum ℂ (fun g : G =>
              (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
                (Finsupp.single (pick g) (Finsupp.single (dg.r g) (1 : ℂ))))
          have hΦ_single : ∀ g c, Φ (Finsupp.single g c) =
              c • Finsupp.single (pick g) (Finsupp.single (dg.r g) (1 : ℂ)) := by
            intro g c
            simp [Φ, Finsupp.lsum_single]
          have hΦ_cross : Φ (crossEval dg S p) = proj p := by
            change Φ (p.sum (fun s a => embed dg s.1 a)) = proj p
            unfold proj Finsupp.sum
            rw [map_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            unfold embed Finsupp.sum
            rw [map_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            dsimp only
            split_ifs with hex
            · exact hΦ_single hex.choose (p s x)
            · exact map_zero Φ
          rw [← hΦ_cross]
          have : crossEval dg S p = (crossEval dg S p).sum Finsupp.single := (Finsupp.sum_single _).symm
          conv_lhs => rw [this]
          unfold Finsupp.sum
          rw [map_sum]
          refine Finset.sum_congr rfl (fun g _ => hΦ_single g _)
        rw [hrepr, hker, Finsupp.sum_zero_index]
      rw [hproj_zero] at hdiff_p
      have hsz : p - (0 : ↥S →₀ (U →₀ ℂ)) = p := by ext t y; simp
      rwa [hsz] at hdiff_p
    · intro f
      let pick : G → ↥S := fun g => ⟨(hcov.cover g).choose, (hcov.cover g).choose_spec.1⟩
      have hpick : ∀ g : G, g ∈ (pick g).1.carrier := fun g => (hcov.cover g).choose_spec.2
      refine ⟨f.sum (fun g c => Finsupp.single (pick g) (Finsupp.single (dg.r g) c)), ?_, ?_⟩
      · unfold Finsupp.sum
        refine Submodule.sum_mem (supportedSub dg S) (fun g _ s hs x hx => ?_)
        have hsp : s = pick g := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hs (Finsupp.single_eq_of_ne hne)
        subst hsp
        rw [Finsupp.single_eq_same] at hx
        have hxr : x = dg.r g := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hx (Finsupp.single_eq_of_ne hne)
        exact ⟨g, hpick g, hxr.symm⟩
      · unfold Finsupp.sum
        rw [map_sum]
        conv_rhs => rw [← Finsupp.sum_single f]
        unfold Finsupp.sum
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [crossEval_single, embed_single_mem dg (pick g).1 (hpick g)]
  · -- Part 6: conditional expectation properties
    refine ⟨?_, ?_, ?_⟩
    · intro a
      ext x
      rw [condExp_apply, embed_apply_mem dg (bunit dg) a ⟨x, rfl⟩, dg.r_unit]
    · intro a f
      constructor
      · ext x
        rw [condExp_apply, ptMul_apply, condExp_apply, convMul_apply]
        by_cases hu : dg.unit x ∈ (embed dg (bunit dg) a).support
        · rw [Finset.sum_eq_single (dg.unit x)]
          · rw [embed_apply_mem dg (bunit dg) a ⟨x, rfl⟩, dg.r_unit]
            by_cases hf : dg.unit x ∈ f.support
            · rw [Finset.sum_eq_single (dg.unit x)]
              · rw [if_pos ⟨by rw [dg.d_unit, dg.r_unit], by simpa [dg.r_unit] using dg.unit_mul (dg.unit x)⟩]
              · intro h _ hne
                split_ifs with hcond
                · exfalso
                  rw [dg.d_unit] at hcond
                  have := dg.unit_mul h
                  rw [← hcond.1] at this
                  exact hne (this.symm.trans hcond.2)
                · rfl
              · intro h; exact absurd hf h
            · rw [Finsupp.notMem_support_iff.mp hf, mul_zero]
              refine Finset.sum_eq_zero (fun h hh => ?_)
              split_ifs with hcond
              · exfalso
                rw [dg.d_unit] at hcond
                have := dg.unit_mul h
                rw [← hcond.1] at this
                exact hf ((this.symm.trans hcond.2) ▸ hh)
              · rfl
          · intro g hg hne
            refine Finset.sum_eq_zero (fun h _ => ?_)
            split_ifs with hcond
            · exfalso
              have hgs : g ∈ (bunit dg).carrier := by
                by_contra hns
                exact Finsupp.mem_support_iff.mp hg (embed_apply_not_mem dg (bunit dg) a hns)
              rcases hgs with ⟨y, rfl⟩
              rw [dg.d_unit] at hcond
              have hmul : dg.mul (dg.unit y) h = h := by
                have := dg.unit_mul h; rwa [← hcond.1] at this
              rw [hmul] at hcond
              have hyx : y = x := by rw [hcond.1, hcond.2, dg.r_unit]
              exact hne (by rw [hyx])
            · rfl
          · intro h; exact absurd hu h
        · have ha0 : a x = 0 := by
            have := Finsupp.notMem_support_iff.mp hu
            rwa [embed_apply_mem dg (bunit dg) a ⟨x, rfl⟩, dg.r_unit] at this
          rw [ha0, zero_mul]
          refine Finset.sum_eq_zero (fun g hg => Finset.sum_eq_zero (fun h _ => ?_))
          split_ifs with hcond
          · exfalso
            have hgs : g ∈ (bunit dg).carrier := by
              by_contra hns
              exact Finsupp.mem_support_iff.mp hg (embed_apply_not_mem dg (bunit dg) a hns)
            rcases hgs with ⟨y, rfl⟩
            rw [dg.d_unit] at hcond
            have hmul : dg.mul (dg.unit y) h = h := by
              have := dg.unit_mul h; rwa [← hcond.1] at this
            rw [hmul] at hcond
            have hyx : y = x := by rw [hcond.1, hcond.2, dg.r_unit]
            exact hu (hyx ▸ hg)
          · rfl
      · ext x
        rw [condExp_apply, ptMul_apply, condExp_apply, convMul_apply]
        by_cases hf : dg.unit x ∈ f.support
        · rw [Finset.sum_eq_single (dg.unit x)]
          · by_cases hu : dg.unit x ∈ (embed dg (bunit dg) a).support
            · rw [Finset.sum_eq_single (dg.unit x)]
              · rw [if_pos ⟨by rw [dg.d_unit, dg.r_unit], by simpa [dg.d_unit] using dg.mul_unit (dg.unit x)⟩,
                    embed_apply_mem dg (bunit dg) a ⟨x, rfl⟩, dg.r_unit]
              · intro h hh hne
                split_ifs with hcond
                · exfalso
                  have hhs : h ∈ (bunit dg).carrier := by
                    by_contra hns
                    exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg (bunit dg) a hns)
                  rcases hhs with ⟨y, rfl⟩
                  rw [dg.d_unit, dg.r_unit] at hcond
                  exact hne (by rw [hcond.1])
                · rfl
              · intro h; exact absurd hu h
            · have ha0 : a x = 0 := by
                have := Finsupp.notMem_support_iff.mp hu
                rwa [embed_apply_mem dg (bunit dg) a ⟨x, rfl⟩, dg.r_unit] at this
              rw [ha0, mul_zero]
              refine Finset.sum_eq_zero (fun h hh => ?_)
              split_ifs with hcond
              · exfalso
                have hhs : h ∈ (bunit dg).carrier := by
                  by_contra hns
                  exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg (bunit dg) a hns)
                rcases hhs with ⟨y, rfl⟩
                rw [dg.d_unit, dg.r_unit] at hcond
                exact hu (hcond.1 ▸ hh)
              · rfl
          · intro g _ hne
            refine Finset.sum_eq_zero (fun h hh => ?_)
            split_ifs with hcond
            · exfalso
              have hhs : h ∈ (bunit dg).carrier := by
                by_contra hns
                exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg (bunit dg) a hns)
              rcases hhs with ⟨y, rfl⟩
              rw [dg.r_unit] at hcond
              have hmul : dg.mul g (dg.unit y) = g := by
                have := dg.mul_unit g; rwa [hcond.1] at this
              rw [hmul] at hcond
              exact hne hcond.2
            · rfl
          · intro h; exact absurd hf h
        · rw [Finsupp.notMem_support_iff.mp hf, zero_mul]
          refine Finset.sum_eq_zero (fun g hg => Finset.sum_eq_zero (fun h hh => ?_))
          split_ifs with hcond
          · exfalso
            have hhs : h ∈ (bunit dg).carrier := by
              by_contra hns
              exact Finsupp.mem_support_iff.mp hh (embed_apply_not_mem dg (bunit dg) a hns)
            rcases hhs with ⟨y, rfl⟩
            rw [dg.r_unit] at hcond
            have hmul : dg.mul g (dg.unit y) = g := by
              have := dg.mul_unit g; rwa [hcond.1] at this
            rw [hmul] at hcond
            exact hf (hcond.2 ▸ hg)
          · rfl
    · intro f
      have hff : ∀ x : U, condExp dg (convMul dg (convStar dg f) f) x =
          ∑ g ∈ f.support, if dg.d g = x then ((‖f g‖ : ℝ) ^ 2 : ℂ) else 0 := by
        intro x
        rw [condExp_apply, convMul_apply]
        have hsum_eq : ∑ g ∈ (convStar dg f).support, ∑ h ∈ f.support,
            (if dg.d g = dg.r h ∧ dg.mul g h = dg.unit x then convStar dg f g * f h else 0) =
          ∑ k ∈ f.support, ∑ h ∈ f.support,
            (if dg.d (dg.inv k) = dg.r h ∧ dg.mul (dg.inv k) h = dg.unit x
              then convStar dg f (dg.inv k) * f h else 0) := by
          refine Finset.sum_bij (fun g _ => dg.inv g) ?_ ?_ ?_ ?_
          · intro g hg
            rw [Finsupp.mem_support_iff, convStar_apply] at hg
            exact Finsupp.mem_support_iff.mpr (fun h0 => hg (by simp [h0]))
          · intro g₁ _ g₂ _ heq
            have := congrArg dg.inv heq
            simpa [dg.inv_inv] using this
          · intro k hk
            refine ⟨dg.inv k, ?_, dg.inv_inv k⟩
            rw [Finsupp.mem_support_iff, convStar_apply, dg.inv_inv]
            exact fun h0 => Finsupp.mem_support_iff.mp hk (star_eq_zero.mp h0)
          · intro g _; rw [dg.inv_inv]
        rw [hsum_eq]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        by_cases hdk : dg.d k = x
        · subst hdk
          rw [if_pos rfl, Finset.sum_eq_single k]
          · rw [if_pos ⟨by rw [dg.d_inv], dg.inv_mul k⟩, convStar_apply, dg.inv_inv,
                Complex.star_def, Complex.conj_mul']
          · intro h _ hne
            split_ifs with hcond
            · exfalso
              have hdkh : dg.d (dg.inv k) = dg.r h := hcond.1
              have hmul : dg.mul k (dg.mul (dg.inv k) h) = h := by
                rw [← dg.mul_assoc (by rw [dg.r_inv]) hdkh, dg.mul_inv]
                have hrh : dg.r k = dg.r h := by rwa [dg.d_inv] at hdkh
                rw [hrh, dg.unit_mul]
              rw [hcond.2, dg.mul_unit] at hmul
              exact hne hmul.symm
            · rfl
          · intro h; exact absurd hk h
        · rw [if_neg hdk]
          refine Finset.sum_eq_zero (fun h _ => ?_)
          split_ifs with hcond
          · exfalso
            have hdk' : dg.d k = x := by
              have := congrArg dg.r hcond.2
              rwa [dg.r_mul hcond.1, dg.r_inv, dg.r_unit] at this
            exact hdk hdk'
          · rfl
      constructor
      · intro x
        rw [hff x]
        have hre : (∑ g ∈ f.support, if dg.d g = x then ((‖f g‖ : ℝ) ^ 2 : ℂ) else 0).re =
            ∑ g ∈ f.support, if dg.d g = x then ‖f g‖ ^ 2 else 0 := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl (fun g _ => by split_ifs <;> simp [← Complex.ofReal_pow])
        have him : (∑ g ∈ f.support, if dg.d g = x then ((‖f g‖ : ℝ) ^ 2 : ℂ) else 0).im = 0 := by
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero (fun g _ => by split_ifs <;> simp [← Complex.ofReal_pow])
        rw [hre, him]
        exact ⟨Finset.sum_nonneg (fun g _ => by split_ifs <;> positivity), rfl⟩
      · intro h0
        ext g
        by_contra hfg
        have hg_mem : g ∈ f.support := Finsupp.mem_support_iff.mpr hfg
        have hre0 : (condExp dg (convMul dg (convStar dg f) f) (dg.d g)).re = 0 := by
          rw [h0]; simp
        rw [hff (dg.d g), Complex.re_sum] at hre0
        have hterm0 : (if dg.d g = dg.d g then ((‖f g‖ : ℝ) ^ 2 : ℂ) else 0).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
            split_ifs <;> simp [← Complex.ofReal_pow] <;> positivity)).mp hre0 g hg_mem
        rw [if_pos rfl, ← Complex.ofReal_pow, Complex.ofReal_re] at hterm0
        exact hfg (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0))
