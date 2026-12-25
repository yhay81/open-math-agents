import OMAStatements.S_mo_468190
import Mathlib

open OMA.S_mo_468190

private lemma ideal_span_fin_range_eq_top_iff {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) :
    Ideal.span (Set.range x) = ⊤ ↔ ∃ c : Fin m → R, ∑ j : Fin m, c j * x j = 1 := by
  constructor
  · intro h
    have hmem : (1 : R) ∈ Ideal.span (Set.range x) := h ▸ Submodule.mem_top
    have hmem' : (1 : R) ∈ Submodule.span R (Set.range x) := hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem'
    rcases hmem' with ⟨c, hc⟩
    refine ⟨fun j => c j, ?_⟩
    simpa [Finsupp.sum_fintype, smul_eq_mul] using hc
  · rintro ⟨c, hc⟩
    rw [Ideal.eq_top_iff_one, ← hc]
    exact Submodule.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private lemma ideal_span_pi_eq_top_iff {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    {m : ℕ} (x : Fin m → ∀ i, R i) :
    Ideal.span (Set.range x) = ⊤ ↔ ∀ i, Ideal.span (Set.range fun j => x j i) = ⊤ := by
  rw [ideal_span_fin_range_eq_top_iff]
  constructor
  · rintro ⟨c, hc⟩ i
    rw [ideal_span_fin_range_eq_top_iff]
    refine ⟨fun j => c j i, ?_⟩
    have hi := congrFun hc i
    simpa [Finset.sum_apply] using hi
  · intro hall
    have hchoose : ∀ i, ∃ c : Fin m → R i, ∑ j : Fin m, c j * x j i = 1 := fun i =>
      (ideal_span_fin_range_eq_top_iff _).mp (hall i)
    choose c hc using hchoose
    refine ⟨fun j i => c i j, ?_⟩
    funext i
    simpa [Finset.sum_apply] using hc i

private lemma isUnit_pi_iff {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (u : ∀ i, R i) :
    IsUnit u ↔ ∀ i, IsUnit (u i) := by
  constructor
  · intro hu i
    exact hu.map (Pi.evalRingHom R i)
  · intro hall
    choose v hv using hall
    refine ⟨⟨u, fun i => ((v i)⁻¹ : (R i)ˣ), ?_, ?_⟩, rfl⟩
    · funext i
      show u i * ↑(v i)⁻¹ = 1
      rw [← hv i, Units.mul_inv]
    · funext i
      show ↑(v i)⁻¹ * u i = 1
      rw [← hv i, Units.inv_mul]

private def piRingHomEquiv {A I : Type*} [CommRing A] {R : I → Type*} [∀ i, CommRing (R i)] :
    (A →+* ∀ i, R i) ≃ ∀ i, (A →+* R i) where
  toFun φ i := (Pi.evalRingHom R i).comp φ
  invFun ψ := RingHom.pi ψ
  left_inv φ := by
    ext a i
    rfl
  right_inv ψ := by
    funext i
    ext a
    rfl

private def closedPointEquiv {A I : Type*} [CommRing A] (J : Ideal A)
    {R : I → Type*} [∀ i, CommRing (R i)] :
    ClosedPoint J (∀ i, R i) ≃ ∀ i, ClosedPoint J (R i) where
  toFun φ i := ⟨(Pi.evalRingHom R i).comp φ.1, fun a ha => congrFun (φ.2 a ha) i⟩
  invFun ψ := ⟨RingHom.pi (fun i => (ψ i).1), fun a ha => funext fun i => (ψ i).2 a ha⟩
  left_inv φ := Subtype.ext (by ext a i; rfl)
  right_inv ψ := funext fun i => Subtype.ext (by ext a; rfl)

private def qcOpenPointEquiv {A I : Type*} [CommRing A] {m : ℕ} (f : Fin m → A)
    {R : I → Type*} [∀ i, CommRing (R i)] :
    QcOpenPoint f (∀ i, R i) ≃ ∀ i, QcOpenPoint f (R i) where
  toFun φ i :=
    ⟨(Pi.evalRingHom R i).comp φ.1,
      (ideal_span_pi_eq_top_iff (fun j => φ.1 (f j))).mp φ.2 i⟩
  invFun ψ :=
    ⟨RingHom.pi (fun i => (ψ i).1),
      (ideal_span_pi_eq_top_iff (fun j i => (ψ i).1 (f j))).mpr fun i => (ψ i).2⟩
  left_inv φ := Subtype.ext (by ext a i; rfl)
  right_inv ψ := funext fun i => Subtype.ext (by ext a; rfl)

private noncomputable def trivialProjEquiv (n : ℕ) {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)] :
    TrivialProjPoint n (∀ i, R i) ≃ ∀ i, TrivialProjPoint n (R i) where
  toFun := Quotient.lift
    (fun x i => Quotient.mk (projSetoid n (R i))
      ⟨fun j => x.1 j i, (ideal_span_pi_eq_top_iff x.1).mp x.2 i⟩)
    (fun x y ⟨u, hu⟩ => funext fun i => Quotient.sound
      ⟨(Units.map (Pi.evalRingHom R i).toMonoidHom) u, fun j => congrFun (hu j) i⟩)
  invFun f :=
    let g : ∀ i, Unimodular n (R i) := fun i => Quotient.out (f i)
    Quotient.mk (projSetoid n (∀ i, R i))
      ⟨fun j i => (g i).1 j, (ideal_span_pi_eq_top_iff _).mpr fun i => (g i).2⟩
  left_inv q := by
    refine Quotient.inductionOn' q fun x => Quotient.sound ?_
    have hrel : ∀ i, ∃ u : (R i)ˣ,
        ∀ j, x.1 j i = (u : R i) *
          (Quotient.out (Quotient.mk (projSetoid n (R i))
            ⟨fun j => x.1 j i, (ideal_span_pi_eq_top_iff x.1).mp x.2 i⟩)).1 j := fun i => by
      have hq : Quotient.mk (projSetoid n (R i))
          (Quotient.out (Quotient.mk (projSetoid n (R i))
            ⟨fun j => x.1 j i, (ideal_span_pi_eq_top_iff x.1).mp x.2 i⟩)) =
          Quotient.mk (projSetoid n (R i))
            ⟨fun j => x.1 j i, (ideal_span_pi_eq_top_iff x.1).mp x.2 i⟩ :=
        Quotient.out_eq _
      exact Quotient.exact hq
    choose u hu using hrel
    refine ⟨⟨fun i => (u i : R i), fun i => (↑(u i)⁻¹ : R i), ?_, ?_⟩, fun j => ?_⟩
    · funext i
      exact (u i).mul_inv
    · funext i
      exact (u i).inv_mul
    · funext i
      exact hu i j
  right_inv f := funext fun i => by
    change Quotient.mk (projSetoid n (R i)) (Quotient.out (f i)) = f i
    exact Quotient.out_eq (f i)

theorem OMA.solution : type_of% @OMA.S_mo_468190.main := by
  intro A _ I R _
  refine ⟨⟨piRingHomEquiv⟩, fun J => ⟨closedPointEquiv J⟩, fun f => ⟨qcOpenPointEquiv f⟩,
    fun n => ⟨trivialProjEquiv n⟩, ?_, ?_⟩
  · intro k
    rw [Ideal.eq_top_iff_one]
    have hk : basisSeq k k = 1 := by simp [basisSeq]
    rw [← hk]
    exact Ideal.subset_span ⟨k, rfl⟩
  · intro htop
    have hmem : (1 : ℕ → ℚ) ∈ Ideal.span (Set.range basisSeq) :=
      htop ▸ Submodule.mem_top
    change (1 : ℕ → ℚ) ∈ Submodule.span (ℕ → ℚ) (Set.range basisSeq) at hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    let k : ℕ := c.support.sup id + 1
    have hsum0 : (c.sum fun j a => a • basisSeq j) k = 0 := by
      rw [Finsupp.sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := by
        have hle : j ≤ c.support.sup id := Finset.le_sup (f := id) hj
        omega
      show c j k * basisSeq j k = 0
      simp [basisSeq, hjk]
    have h1 : (1 : ℕ → ℚ) k = 0 := hc ▸ hsum0
    norm_num at h1
