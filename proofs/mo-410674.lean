import OMAStatements.S_mo_410674
import Mathlib

namespace MO410674

open OMA.S_mo_410674

private lemma built_invariant {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) : ∀ (g : ℤ_[p]ˣ) (x : M), x ∈ F → rho g x ∈ F := by
  induction h with
  | zero =>
    intro g x hx
    rw [Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | @cell _ F' m b _ _ hact ih =>
    intro g x hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨f, hf, y, hy, rfl⟩ := hx
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨r, rfl⟩ := hy
    rw [map_add, map_smul]
    have h1 : rho g f ∈ F' ⊔ Submodule.span ℤ_[p] {b} :=
      Submodule.mem_sup_left (ih g f hf)
    have h2 : r • (rho g b - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b) ∈ F' ⊔ Submodule.span ℤ_[p] {b} :=
      Submodule.mem_sup_left (Submodule.smul_mem _ r (hact g))
    have h3 : (r * ((g ^ m : ℤ_[p]ˣ) : ℤ_[p])) • b ∈ F' ⊔ Submodule.span ℤ_[p] {b} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    have heq : rho g f + r • rho g b =
        rho g f + r • (rho g b - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b) +
          (r * ((g ^ m : ℤ_[p]ˣ) : ℤ_[p])) • b := by
      rw [smul_sub, mul_smul]
      abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3

private lemma built_free_finrank {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) :
    Module.Free ℤ_[p] F ∧ Module.Finite ℤ_[p] F ∧ n = Module.finrank ℤ_[p] F := by
  induction h with
  | zero =>
    refine ⟨inferInstance, inferInstance, ?_⟩
    symm
    exact Module.finrank_zero_of_subsingleton
  | @cell k F m b _ hfree _ ih =>
    obtain ⟨hFr, hFi, hrank⟩ := ih
    let e : (F × ℤ_[p]) ≃ₗ[ℤ_[p]] (F ⊔ Submodule.span ℤ_[p] {b} : Submodule ℤ_[p] M) :=
      { toFun := fun ⟨f, r⟩ => ⟨f.1 + r • b,
          Submodule.add_mem _ (Submodule.mem_sup_left f.2)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩))⟩
        map_add' := fun ⟨f1, r1⟩ ⟨f2, r2⟩ => by
          apply Subtype.ext; dsimp; rw [add_smul]; abel
        map_smul' := fun c ⟨f, r⟩ => by
          apply Subtype.ext; dsimp; rw [smul_add, mul_smul]
        invFun := fun x =>
          have hx : x.1 ∈ F ⊔ Submodule.span ℤ_[p] {b} := x.2
          have hex : ∃ p : F × ℤ_[p], p.1.1 + p.2 • b = x.1 := by
            rw [Submodule.mem_sup] at hx
            obtain ⟨f, hf, y, hy, hfy⟩ := hx
            rw [Submodule.mem_span_singleton] at hy
            obtain ⟨r, hr⟩ := hy
            exact ⟨(⟨f, hf⟩, r), by simpa [hr] using hfy⟩
          Classical.choose hex
        left_inv := fun ⟨f, r⟩ => by
          dsimp only
          generalize_proofs hex
          set q : F × ℤ_[p] := Classical.choose hex
          have hq : q.1.1 + q.2 • b = f.1 + r • b := Classical.choose_spec hex
          have hr : (q.2 - r) • b ∈ F := by
            have : (q.2 - r) • b = f.1 - q.1.1 := by
              have h2 := eq_sub_of_add_eq' hq
              rw [sub_smul, h2]; abel
            rw [this]
            exact Submodule.sub_mem _ f.2 q.1.2
          have hreq : q.2 = r := sub_eq_zero.mp (hfree _ hr)
          have hfeq : q.1 = f := Subtype.ext (by
            rw [hreq] at hq
            exact add_right_cancel hq)
          exact Prod.ext hfeq hreq
        right_inv := fun x => by
          dsimp only
          generalize_proofs hex
          exact Subtype.ext (Classical.choose_spec hex) }
    haveI : Module.Free ℤ_[p] (F × ℤ_[p]) := Module.Free.prod ℤ_[p] F ℤ_[p]
    haveI : Module.Finite ℤ_[p] (F × ℤ_[p]) := Module.Finite.prod
    refine ⟨Module.Free.of_equiv e, Module.Finite.equiv e, ?_⟩
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self, hrank]

private lemma built_submodule_of_equiv {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) :
    ∀ {M' : Type} [AddCommGroup M'] [Module ℤ_[p] M']
      (rho' : ℤ_[p]ˣ →* Module.End ℤ_[p] M') (i : M' →ₗ[ℤ_[p]] M),
      Function.Injective i → (∀ g x, i (rho' g x) = rho g (i x)) → (∀ x, i x ∈ F) →
      ∃ k : ℕ, Built rho' k ⊤ := by
  induction h with
  | zero =>
    intro M' _ _ rho' i hi _ hmem
    have hbot : (⊤ : Submodule ℤ_[p] M') = ⊥ := by
      ext x; simp only [Submodule.mem_top, Submodule.mem_bot, true_iff]
      apply hi
      have := hmem x
      rwa [Submodule.mem_bot, ← map_zero i] at this
    exact ⟨0, hbot ▸ Built.zero⟩
  | @cell n F m b hF hfree hact ih =>
    intro M' _ _ rho' i hi heq hmem
    have huniq : ∀ y ∈ F ⊔ Submodule.span ℤ_[p] {b}, ∃! r : ℤ_[p], y - r • b ∈ F := by
      intro y hy
      rw [Submodule.mem_sup] at hy
      obtain ⟨f, hf, z, hz, rfl⟩ := hy
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      refine ⟨r, by simpa using hf, fun r' hr' => ?_⟩
      have hdiff : (r - r') • b ∈ F := by
        have : (r - r') • b = (f + r • b - r' • b) - f := by rw [sub_smul]; abel
        rw [this]
        exact Submodule.sub_mem _ hr' hf
      exact (sub_eq_zero.mp (hfree _ hdiff)).symm
    let π : M' →ₗ[ℤ_[p]] ℤ_[p] :=
      { toFun := fun x => Classical.choose (huniq (i x) (hmem x))
        map_add' := fun x y => by
          have hx := (Classical.choose_spec (huniq (i x) (hmem x))).1
          have hy := (Classical.choose_spec (huniq (i y) (hmem y))).1
          have hxy := (huniq (i (x + y)) (hmem (x + y))).unique
            (Classical.choose_spec (huniq (i (x + y)) (hmem (x + y)))).1
            (by
              rw [map_add, add_smul]
              have : i x + i y - (Classical.choose (huniq (i x) (hmem x)) • b +
                  Classical.choose (huniq (i y) (hmem y)) • b) =
                  (i x - Classical.choose (huniq (i x) (hmem x)) • b) +
                  (i y - Classical.choose (huniq (i y) (hmem y)) • b) := by abel
              rw [this]
              exact Submodule.add_mem _ hx hy)
          exact hxy
        map_smul' := fun c x => by
          have hx := (Classical.choose_spec (huniq (i x) (hmem x))).1
          refine (huniq (i (c • x)) (hmem (c • x))).unique
            (Classical.choose_spec (huniq (i (c • x)) (hmem (c • x)))).1 ?_
          rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, ← smul_sub]
          exact Submodule.smul_mem _ c hx }
    have hπ_spec : ∀ x : M', i x - π x • b ∈ F :=
      fun x => (Classical.choose_spec (huniq (i x) (hmem x))).1
    have hπ_act : ∀ (g : ℤ_[p]ˣ) (x : M'), π (rho' g x) = ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) * π x := by
      intro g x
      have hf : i x - π x • b ∈ F := hπ_spec x
      have h1 : rho g (i x - π x • b) ∈ F := built_invariant hF g _ hf
      have h2 : π x • (rho g b - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b) ∈ F :=
        Submodule.smul_mem _ _ (hact g)
      have h3 : i (rho' g x) - (((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) * π x) • b ∈ F := by
        rw [heq]
        have : rho g (i x) - (((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) * π x) • b =
            rho g (i x - π x • b) + π x • (rho g b - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b) := by
          rw [map_sub, map_smul, smul_sub, mul_comm, mul_smul]
          abel
        rw [this]
        exact Submodule.add_mem _ h1 h2
      exact (huniq (i (rho' g x)) (hmem (rho' g x))).unique (hπ_spec (rho' g x)) h3
    let K : Submodule ℤ_[p] M' := LinearMap.ker π
    let rhoK : ℤ_[p]ˣ →* Module.End ℤ_[p] K :=
      { toFun := fun g =>
          { toFun := fun x => ⟨rho' g x.1, by
              rw [LinearMap.mem_ker, hπ_act, LinearMap.mem_ker.mp x.2, mul_zero]⟩
            map_add' := fun x y => Subtype.ext (map_add _ _ _)
            map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
        map_one' := by ext x; simp
        map_mul' := fun g h => by ext x; simp }
    have hK_mem : ∀ x : K, i x.1 ∈ F := fun x => by
      have := hπ_spec x.1
      rwa [LinearMap.mem_ker.mp x.2, zero_smul, sub_zero] at this
    obtain ⟨k, hkK⟩ := ih rhoK (i.comp K.subtype) (hi.comp Subtype.val_injective)
      (fun g x => heq g x.1) hK_mem
    have hlift : ∀ (j : ℕ) (G : Submodule ℤ_[p] K), Built rhoK j G →
        Built rho' j (G.map K.subtype) := by
      intro j G hG
      induction hG with
      | zero => simpa using Built.zero (rho := rho')
      | @cell j G m' b' _ hfr' hact' ih' =>
        rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
        exact Built.cell m' b'.1 ih'
          (fun r hr => by
            obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp hr
            have : r • b' = y := Subtype.ext hyeq.symm
            exact hfr' r (this ▸ hy))
          (fun g => Submodule.mem_map.mpr ⟨_, hact' g, rfl⟩)
    have hK_built : Built rho' k K := by
      have := hlift k ⊤ hkK
      simpa [Submodule.map_subtype_top] using this
    let I : Ideal ℤ_[p] := LinearMap.range π
    by_cases hI0 : I = ⊥
    · have hKtop : K = ⊤ := by
        ext x; simp only [K, LinearMap.mem_ker, Submodule.mem_top, iff_true]
        have : π x ∈ I := ⟨x, rfl⟩
        rwa [hI0, Submodule.mem_bot] at this
      exact ⟨k, hKtop ▸ hK_built⟩
    · obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I)
      have hane : a ≠ 0 := fun h0 => hI0 (by rw [ha, h0, Submodule.span_zero_singleton])
      have ha_mem : a ∈ I := ha.symm ▸ Submodule.mem_span_singleton_self a
      obtain ⟨b', hb'⟩ := ha_mem
      have htop : K ⊔ Submodule.span ℤ_[p] {b'} = ⊤ := by
        ext x; simp only [Submodule.mem_top, iff_true]
        have hxI : π x ∈ Ideal.span {a} := by change π x ∈ Submodule.span ℤ_[p] {a}; rw [← ha]; exact ⟨x, rfl⟩
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hxI
        have hkx : x - r • b' ∈ K := by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hb', hr, mul_comm, sub_self]
        rw [show x = (x - r • b') + r • b' by abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hkx)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩))
      refine ⟨k + 1, htop ▸ Built.cell m b' hK_built ?_ ?_⟩
      · intro r hr
        rw [LinearMap.mem_ker, map_smul, smul_eq_mul, hb'] at hr
        exact (mul_eq_zero.mp hr).resolve_right hane
      · intro g
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hπ_act, hb', sub_self]

private lemma built_diag {p : ℕ} [Fact p.Prime] (k : ℕ) (w : Fin k → ℤ) :
    Built (diagRep (p := p) (fun j => twist (w j))) k ⊤ := by
  induction k with
  | zero =>
    have hbot : (⊤ : Submodule ℤ_[p] (Fin 0 → ℤ_[p])) = ⊥ := Subsingleton.elim _ _
    exact hbot ▸ Built.zero
  | succ k ih =>
    let F : Submodule ℤ_[p] (Fin (k + 1) → ℤ_[p]) :=
      { carrier := {v | v (Fin.last k) = 0}
        add_mem' := fun {a b} h1 h2 => by
          change a (Fin.last k) + b (Fin.last k) = 0
          change a (Fin.last k) = 0 at h1; change b (Fin.last k) = 0 at h2
          rw [h1, h2, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} h => by
          change c * x (Fin.last k) = 0
          change x (Fin.last k) = 0 at h
          rw [h, mul_zero] }
    let lift : ∀ (n : ℕ) (G : Submodule ℤ_[p] (Fin k → ℤ_[p])),
        Built (diagRep (p := p) (fun j => twist (w j.castSucc))) n G →
        Built (diagRep (p := p) (fun j => twist (w j))) n
          (G.map (LinearMap.pi fun j : Fin (k + 1) =>
            if h : j.val < k then LinearMap.proj (⟨j.val, h⟩ : Fin k) else 0)) := by
      let emb : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (k + 1) → ℤ_[p]) :=
        LinearMap.pi fun j : Fin (k + 1) =>
          if h : j.val < k then LinearMap.proj (⟨j.val, h⟩ : Fin k) else 0
      have hemb_inj : Function.Injective emb := by
        intro u v h
        funext i
        have := congrFun h i.castSucc
        simpa [emb, i.isLt] using this
      have hemb_act : ∀ g u, emb (diagRep (fun j => twist (w j.castSucc)) g u) =
          diagRep (fun j => twist (w j)) g (emb u) := by
        intro g u; funext j
        by_cases hj : j.val < k
        · simp [emb, diagRep, hj, twist]
        · simp [emb, diagRep, hj]
      intro n G hG
      induction hG with
      | zero => simpa using Built.zero
      | @cell n G m b _ hfr hact ih' =>
        rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
        exact Built.cell m (emb b) ih'
          (fun r hr => by
            obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp hr
            have : r • b = y := hemb_inj (by rw [map_smul, hyeq])
            exact hfr r (this ▸ hy))
          (fun g => Submodule.mem_map.mpr ⟨_, hact g, by rw [map_sub, map_smul, hemb_act]⟩)
    let emb : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (k + 1) → ℤ_[p]) :=
      LinearMap.pi fun j : Fin (k + 1) =>
        if h : j.val < k then LinearMap.proj (⟨j.val, h⟩ : Fin k) else 0
    have hF_eq : (⊤ : Submodule ℤ_[p] (Fin k → ℤ_[p])).map emb = F := by
      ext v; constructor
      · rintro ⟨u, _, rfl⟩; simp [F, emb]
      · intro hv
        refine ⟨fun i => v i.castSucc, trivial, ?_⟩
        funext j
        by_cases hj : j.val < k
        · simp [emb, hj]
        · have hjlast : j = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
          subst hjlast; simpa [emb] using hv.symm
    have hF_built : Built (diagRep (p := p) (fun j => twist (w j))) k F :=
      hF_eq ▸ lift k ⊤ (ih (fun j => w j.castSucc))
    let e : Fin (k + 1) → ℤ_[p] := Pi.single (Fin.last k) 1
    have htop : F ⊔ Submodule.span ℤ_[p] {e} = ⊤ := by
      ext v; simp only [Submodule.mem_top, iff_true]
      have h1 : v - v (Fin.last k) • e ∈ F := by simp [F, e]
      rw [show v = (v - v (Fin.last k) • e) + v (Fin.last k) • e by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
    refine htop ▸ Built.cell (w (Fin.last k)) e hF_built ?_ ?_
    · intro r hr
      simpa [F, e] using hr
    · intro g
      simp [F, e, diagRep, twist]

private lemma built_no_eigenvector {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {chi : ℤ_[p]ˣ →* ℤ_[p]ˣ}
    (hchi : ∀ m : ℤ, chi ≠ twist m) {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) :
    ∀ v ∈ F, (∀ g : ℤ_[p]ˣ, rho g v = ((chi g : ℤ_[p]ˣ) : ℤ_[p]) • v) → v = 0 := by
  induction h with
  | zero => intro v hv _; exact (Submodule.mem_bot ℤ_[p]).mp hv
  | @cell n F m b hF hfree hact ih =>
    intro v hv heig
    rw [Submodule.mem_sup] at hv
    obtain ⟨f, hf, z, hz, rfl⟩ := hv
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨r, rfl⟩ := hz
    by_cases hr : r = 0
    · subst hr; simpa using ih f hf (by simpa using heig)
    · exfalso
      have hall : ∀ g : ℤ_[p]ˣ, chi g = twist m g := by
        intro g
        have h1 : rho g (f + r • b) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • (f + r • b) =
            (((chi g : ℤ_[p]ˣ) : ℤ_[p]) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p])) • f +
            ((((chi g : ℤ_[p]ˣ) : ℤ_[p]) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p])) * r) • b := by
          rw [heig g]; module
        have h2 : rho g (f + r • b) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • (f + r • b) =
            (rho g f - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • f) +
            r • (rho g b - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b) := by
          rw [map_add, map_smul, smul_add, smul_sub]
          have : r • (((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b) = ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • (r • b) := by
            rw [smul_comm]
          rw [this]; abel
        have hmemF : rho g (f + r • b) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • (f + r • b) ∈ F := by
          rw [h2]
          exact Submodule.add_mem _
            (Submodule.sub_mem _ (built_invariant hF g f hf) (Submodule.smul_mem _ _ hf))
            (Submodule.smul_mem _ _ (hact g))
        have hfF : (((chi g : ℤ_[p]ˣ) : ℤ_[p]) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p])) • f ∈ F :=
          Submodule.smul_mem _ _ hf
        have hbF : ((((chi g : ℤ_[p]ˣ) : ℤ_[p]) - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p])) * r) • b ∈ F := by
          have := Submodule.sub_mem _ hmemF hfF
          rw [h1] at this
          simpa using this
        have hzero := (mul_eq_zero.mp (hfree _ hbF)).resolve_right hr
        exact Units.ext (sub_eq_zero.mp hzero)
      exact hchi m (MonoidHom.ext hall)

private lemma toZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  have h1 : PadicInt.toZMod x = 0 ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; rfl
  rw [h1, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne (PadicInt.norm_le_one x) h, ne_of_lt⟩

private lemma exists_bad_char (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ chi : ℤ_[p]ˣ →* ℤ_[p]ˣ, Continuous chi ∧ ∀ m : ℤ, chi ≠ twist m := by
  have hp_prime : p.Prime := Fact.out
  let red : ℤ_[p]ˣ →* (ZMod p)ˣ := Units.map (PadicInt.toZMod.toMonoidHom)
  let qchar : (ZMod p)ˣ →* ℤ_[p]ˣ :=
    { toFun := fun u => if quadraticChar (ZMod p) (u : ZMod p) = -1 then -1 else 1
      map_one' := by simp
      map_mul' := fun u v => by
        have hu : quadraticChar (ZMod p) (u : ZMod p) = 1 ∨ quadraticChar (ZMod p) (u : ZMod p) = -1 :=
          quadraticChar_dichotomy (Units.ne_zero u)
        have hv : quadraticChar (ZMod p) (v : ZMod p) = 1 ∨ quadraticChar (ZMod p) (v : ZMod p) = -1 :=
          quadraticChar_dichotomy (Units.ne_zero v)
        rw [Units.val_mul, map_mul]
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv] }
  let chi : ℤ_[p]ˣ →* ℤ_[p]ˣ := qchar.comp red
  have hcont : Continuous chi := by
    have hloc : IsLocallyConstant (fun g : ℤ_[p]ˣ => PadicInt.toZMod (g : ℤ_[p])) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hopen : IsOpen {h : ℤ_[p]ˣ | PadicInt.toZMod (h : ℤ_[p]) = PadicInt.toZMod (g : ℤ_[p])} := by
        have heq : {h : ℤ_[p]ˣ | PadicInt.toZMod (h : ℤ_[p]) = PadicInt.toZMod (g : ℤ_[p])} =
            {h : ℤ_[p]ˣ | ‖(h : ℤ_[p]) - (g : ℤ_[p])‖ < 1} := by
          ext h
          change PadicInt.toZMod (h : ℤ_[p]) = PadicInt.toZMod (g : ℤ_[p]) ↔ ‖(h : ℤ_[p]) - (g : ℤ_[p])‖ < 1
          rw [← sub_eq_zero, ← map_sub, toZMod_eq_zero_iff]
        rw [heq]
        exact (isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const)) continuous_const)
      exact Filter.mem_of_superset (hopen.mem_nhds rfl) fun h hh => hh
    have hloc_red : IsLocallyConstant red := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      exact Filter.mem_of_superset ((IsLocallyConstant.iff_eventually_eq _).mp hloc g) fun h hh => Units.ext hh
    exact (hloc_red.comp qchar).continuous
  have hne : ∀ m : ℤ, chi ≠ twist m := by
    intro m heq
    have h1p_unit : IsUnit (1 + (p : ℤ_[p])) := by
      rw [PadicInt.isUnit_iff]
      by_contra hne1
      have hlt : ‖1 + (p : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
      have := (toZMod_eq_zero_iff _).mpr hlt
      simp at this
    let u : ℤ_[p]ˣ := h1p_unit.unit
    have hchi_u : chi u = 1 := by
      have : red u = 1 := Units.ext (by simp [red, u])
      simp [chi, qchar, this]
    have hpow_u : u ^ m = 1 := by
      have := congrArg (fun φ => φ u) heq
      simpa [hchi_u, twist] using this.symm
    have hm0 : m = 0 := by
      by_contra hmn
      have hpos_pow : ∀ k : ℕ, 0 < k → (u : ℤ_[p]) ^ k ≠ 1 := by
        intro k hk heqk
        have huval : (u : ℤ_[p]) = ((1 + p : ℕ) : ℤ_[p]) := by simp [u]
        rw [huval, ← Nat.cast_pow, ← Nat.cast_one (R := ℤ_[p])] at heqk
        have hnat : (1 + p) ^ k = 1 := Nat.cast_injective heqk
        have hgt : 1 < (1 + p) ^ k := one_lt_pow₀ (by have := hp_prime.two_le; omega) hk.ne'
        omega
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hk : 0 < (-m).toNat := by omega
        have h1 : (u : ℤ_[p]) ^ (-m).toNat = 1 := by
          have : u ^ (-m) = 1 := by rw [zpow_neg, hpow_u, inv_one]
          have := congrArg Units.val this
          rw [show (-m) = ((-m).toNat : ℤ) by omega, zpow_natCast] at this
          simpa using this
        exact hpos_pow _ hk h1
      · have hk : 0 < m.toNat := by omega
        have h1 : (u : ℤ_[p]) ^ m.toNat = 1 := by
          have := congrArg Units.val hpow_u
          rw [show m = (m.toNat : ℤ) by omega, zpow_natCast] at this
          simpa using this
        exact hpos_pow _ hk h1
    subst hm0
    have hring : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hring
    have hane : a ≠ 0 := fun h0 => ha (h0 ▸ IsSquare.zero)
    have hlift_unit : IsUnit ((a.val : ℕ) : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff]
      by_contra hne1
      have hlt : ‖((a.val : ℕ) : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
      have := (toZMod_eq_zero_iff _).mpr hlt
      exact hane (by simpa [ZMod.natCast_zmod_val] using this)
    let v : ℤ_[p]ˣ := hlift_unit.unit
    have hred_v : (red v : ZMod p) = a := by simp [red, v]
    have hq_v : quadraticChar (ZMod p) a = -1 :=
      (quadraticChar_neg_one_iff_not_isSquare).mpr ha
    have hchi_v : chi v = -1 := by
      simp only [chi, qchar, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, hred_v]
      rw [hq_v, if_pos rfl]
    have h1 := congrArg (fun φ => φ v) heq
    simp [hchi_v, twist] at h1
  exact ⟨chi, hcont, hne⟩

private lemma main_proof :
    (∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
      (rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M),
      (∀ n : ℕ, Built rho n ⊤ → n = Module.finrank ℤ_[p] M) ∧
      (∀ (k : ℕ) (w : Fin k → ℤ) (i : M →ₗ[ℤ_[p]] (Fin k → ℤ_[p])), Function.Injective i →
        (∀ g x, i (rho g x) = diagRep (fun j => twist (w j)) g (i x)) →
        Built rho (Module.finrank ℤ_[p] M) ⊤) ∧
      (∀ (M' : Type) [AddCommGroup M'] [Module ℤ_[p] M'] (rho' : ℤ_[p]ˣ →* Module.End ℤ_[p] M')
        (i : M' →ₗ[ℤ_[p]] M) (n : ℕ), Function.Injective i → (∀ g x, i (rho' g x) = rho g (i x)) →
        Built rho n ⊤ → Built rho' (Module.finrank ℤ_[p] M') ⊤)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ chi : ℤ_[p]ˣ →* ℤ_[p]ˣ, Continuous chi ∧
      (∀ m : ℤ, chi ≠ twist m) ∧
      (∀ (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M) (n : ℕ),
        Built rho n ⊤ → ∀ v : M, (∀ g, rho g v = ((chi g : ℤ_[p]ˣ) : ℤ_[p]) • v) → v = 0) ∧
      (∀ (k : ℕ) (psi : Fin k → (ℤ_[p]ˣ →* ℤ_[p]ˣ)), (∃ i, psi i = chi) →
        ∀ n : ℕ, ¬ Built (diagRep psi) n ⊤)) := by
  constructor
  · intro p _ M _ _ rho
    have h1 : ∀ n : ℕ, Built rho n ⊤ → n = Module.finrank ℤ_[p] M := fun n h => by
      have := (built_free_finrank h).2.2
      rwa [finrank_top] at this
    refine ⟨h1, ?_, ?_⟩
    · intro k w i hi heq
      obtain ⟨m, hm⟩ := built_submodule_of_equiv (built_diag (p := p) k w) rho i hi heq (fun _ => trivial)
      rwa [h1 m hm] at hm
    · intro M' _ _ rho' i n hi heq hB
      obtain ⟨m, hm⟩ := built_submodule_of_equiv hB rho' i hi heq (fun _ => trivial)
      have hmr : m = Module.finrank ℤ_[p] M' := by
        have := (built_free_finrank hm).2.2
        rwa [finrank_top] at this
      rwa [hmr] at hm
  · intro p _ hp2
    obtain ⟨chi, hcont, hne⟩ := exists_bad_char p hp2
    refine ⟨chi, hcont, hne, ?_, ?_⟩
    · intro M _ _ rho n hB v heig
      exact built_no_eigenvector hne hB v trivial heig
    · intro k psi ⟨i, hi⟩ n hB
      let v : Fin k → ℤ_[p] := Pi.single i 1
      have hv0 : v = 0 := built_no_eigenvector hne hB v trivial fun g => by
        funext j
        by_cases hj : j = i
        · subst hj; simp [v, diagRep, hi]
        · simp [v, diagRep, Pi.single_eq_of_ne hj]
      have : (1 : ℤ_[p]) = 0 := by simpa [v] using congrFun hv0 i
      exact one_ne_zero this

end MO410674

theorem OMA.solution : type_of% @OMA.S_mo_410674.main := MO410674.main_proof
