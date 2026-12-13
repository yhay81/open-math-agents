import OMAStatements.S_mo_490784

/-!
# Proof of the non-trivial perfect direct-limit group construction

We construct `G` as the quotient of `ℕ × F` by `(m, x) ~ (n, y) ↔ ∃ k ≥ max m n,
φ^[k - m] x = φ^[k - n] y`, equip `G` with the telescope group structure, and define
`ι n x = ⟦(n, x)⟧`. Injectivity of `φ` implies each `ι n` is injective (hence `Nontrivial F →
Nontrivial G`), and `ι n x = ι (n + 1) (φ x)` together with `φ x ∈ commutator F` puts every
element of `G` into `commutator G`.
-/

namespace OMA.S_mo_490784_Proof

private lemma iter_hom_mul {F : Type} [Group F] (φ : F →* F) :
    ∀ (k : ℕ) (x y : F), φ^[k] (x * y) = φ^[k] x * φ^[k] y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', iter_hom_mul φ k x y, map_mul]

private lemma iter_hom_one {F : Type} [Group F] (φ : F →* F) :
    ∀ (k : ℕ), φ^[k] (1 : F) = 1
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_hom_one φ k, map_one]

private lemma iter_hom_inv {F : Type} [Group F] (φ : F →* F) :
    ∀ (k : ℕ) (x : F), φ^[k] (x⁻¹) = (φ^[k] x)⁻¹
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iter_hom_inv φ k x, map_inv]

private lemma iter_add {F : Type} (φ : F → F) (a b : ℕ) (x : F) :
    φ^[a + b] x = φ^[a] (φ^[b] x) :=
  Function.iterate_add_apply φ a b x

private def dirRel {F : Type} [Group F] (φ : F →* F) (a b : ℕ × F) : Prop :=
  ∃ k : ℕ, a.1 ≤ k ∧ b.1 ≤ k ∧ φ^[k - a.1] a.2 = φ^[k - b.1] b.2

private lemma dirRel_equiv {F : Type} [Group F] (φ : F →* F) : Equivalence (dirRel φ) where
  refl a := ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩
  symm := by
    rintro a b ⟨k, ha, hb, hk⟩
    exact ⟨k, hb, ha, hk.symm⟩
  trans := by
    rintro a b c ⟨k₁, ha1, hb1, h1⟩ ⟨k₂, hb2, hc2, h2⟩
    refine ⟨max k₁ k₂, le_trans ha1 (le_max_left _ _), le_trans hc2 (le_max_right _ _), ?_⟩
    have e1 : max k₁ k₂ - a.1 = (max k₁ k₂ - k₁) + (k₁ - a.1) := by omega
    have e2 : max k₁ k₂ - b.1 = (max k₁ k₂ - k₁) + (k₁ - b.1) := by omega
    have e3 : max k₁ k₂ - b.1 = (max k₁ k₂ - k₂) + (k₂ - b.1) := by omega
    have e4 : max k₁ k₂ - c.1 = (max k₁ k₂ - k₂) + (k₂ - c.1) := by omega
    calc
      φ^[max k₁ k₂ - a.1] a.2
        = φ^[max k₁ k₂ - k₁] (φ^[k₁ - a.1] a.2) := by rw [e1, iter_add]
      _ = φ^[max k₁ k₂ - k₁] (φ^[k₁ - b.1] b.2) := by rw [h1]
      _ = φ^[max k₁ k₂ - b.1] b.2 := by rw [← iter_add, ← e2]
      _ = φ^[max k₁ k₂ - k₂] (φ^[k₂ - b.1] b.2) := by rw [e3, iter_add]
      _ = φ^[max k₁ k₂ - k₂] (φ^[k₂ - c.1] c.2) := by rw [h2]
      _ = φ^[max k₁ k₂ - c.1] c.2 := by rw [← iter_add, ← e4]

private def dirSetoid {F : Type} [Group F] (φ : F →* F) : Setoid (ℕ × F) :=
  ⟨dirRel φ, dirRel_equiv φ⟩

private def mulRaw {F : Type} [Group F] (φ : F →* F) (a b : ℕ × F) : ℕ × F :=
  (max a.1 b.1, φ^[max a.1 b.1 - a.1] a.2 * φ^[max a.1 b.1 - b.1] b.2)

private lemma mulRaw_compat {F : Type} [Group F] (φ : F →* F)
    {a₁ a₂ b₁ b₂ : ℕ × F} (ha : dirRel φ a₁ a₂) (hb : dirRel φ b₁ b₂) :
    dirRel φ (mulRaw φ a₁ b₁) (mulRaw φ a₂ b₂) := by
  obtain ⟨ka, ha1, ha2, hka⟩ := ha
  obtain ⟨kb, hb1, hb2, hkb⟩ := hb
  let K := max (max (max a₁.1 b₁.1) (max a₂.1 b₂.1)) (max ka kb)
  refine ⟨K, ?_, ?_, ?_⟩
  · dsimp only [mulRaw]; omega
  · dsimp only [mulRaw]; omega
  simp only [mulRaw, iter_hom_mul]
  have e1 : K - max a₁.1 b₁.1 + (max a₁.1 b₁.1 - a₁.1) = (K - ka) + (ka - a₁.1) := by omega
  have e2 : K - max a₂.1 b₂.1 + (max a₂.1 b₂.1 - a₂.1) = (K - ka) + (ka - a₂.1) := by omega
  have e3 : K - max a₁.1 b₁.1 + (max a₁.1 b₁.1 - b₁.1) = (K - kb) + (kb - b₁.1) := by omega
  have e4 : K - max a₂.1 b₂.1 + (max a₂.1 b₂.1 - b₂.1) = (K - kb) + (kb - b₂.1) := by omega
  rw [← iter_add, ← iter_add, ← iter_add, ← iter_add, e1, e2, e3, e4,
    iter_add, iter_add, iter_add, iter_add, hka, hkb]

private lemma invRaw_compat {F : Type} [Group F] (φ : F →* F)
    {a b : ℕ × F} (h : dirRel φ a b) :
    dirRel φ (a.1, a.2⁻¹) (b.1, b.2⁻¹) := by
  obtain ⟨k, ha, hb, hk⟩ := h
  exact ⟨k, ha, hb, by simp [iter_hom_inv, hk]⟩

private def dirGroup {F : Type} [Group F] (φ : F →* F) : Group (Quotient (dirSetoid φ)) :=
  letI := dirSetoid φ
  { mul := Quotient.lift₂ (fun a b => ⟦mulRaw φ a b⟧) (fun _ _ _ _ ha hb =>
      Quotient.sound (mulRaw_compat φ ha hb))
    one := ⟦(0, 1)⟧
    inv := Quotient.lift (fun a => ⟦(a.1, a.2⁻¹)⟧) (fun _ _ h =>
      Quotient.sound (invRaw_compat φ h))
    mul_assoc := by
      intro x y z
      refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
      refine ⟨max (max a.1 b.1) c.1, le_refl _, ?_, ?_⟩
      · dsimp only [mulRaw]; omega
      simp only [mulRaw, iter_hom_mul, ← iter_add]
      have e1 : max (max a.1 b.1) c.1 - max (max a.1 b.1) c.1 +
          (max (max a.1 b.1) c.1 - max a.1 b.1 + (max a.1 b.1 - a.1)) =
          max (max a.1 b.1) c.1 - a.1 := by omega
      have e2 : max (max a.1 b.1) c.1 - max (max a.1 b.1) c.1 +
          (max (max a.1 b.1) c.1 - max a.1 b.1 + (max a.1 b.1 - b.1)) =
          max (max a.1 b.1) c.1 - b.1 := by omega
      have e3 : max (max a.1 b.1) c.1 - max (max a.1 b.1) c.1 +
          (max (max a.1 b.1) c.1 - c.1) = max (max a.1 b.1) c.1 - c.1 := by omega
      have e4 : max (max a.1 b.1) c.1 - max a.1 (max b.1 c.1) +
          (max a.1 (max b.1 c.1) - a.1) = max (max a.1 b.1) c.1 - a.1 := by omega
      have e5 : max (max a.1 b.1) c.1 - max a.1 (max b.1 c.1) +
          (max a.1 (max b.1 c.1) - max b.1 c.1 + (max b.1 c.1 - b.1)) =
          max (max a.1 b.1) c.1 - b.1 := by omega
      have e6 : max (max a.1 b.1) c.1 - max a.1 (max b.1 c.1) +
          (max a.1 (max b.1 c.1) - max b.1 c.1 + (max b.1 c.1 - c.1)) =
          max (max a.1 b.1) c.1 - c.1 := by omega
      rw [e1, e2, e3, e4, e5, e6, mul_assoc]
    one_mul := by
      intro x
      refine Quotient.inductionOn x fun a => Quotient.sound ?_
      refine ⟨a.1, by simp [mulRaw], le_refl _, ?_⟩
      simp [mulRaw, iter_hom_one]
    mul_one := by
      intro x
      refine Quotient.inductionOn x fun a => Quotient.sound ?_
      refine ⟨a.1, by simp [mulRaw], le_refl _, ?_⟩
      simp [mulRaw, iter_hom_one]
    inv_mul_cancel := by
      intro x
      refine Quotient.inductionOn x fun a => Quotient.sound ?_
      refine ⟨a.1, by simp [mulRaw], Nat.zero_le _, ?_⟩
      simp [mulRaw, iter_hom_one] }

open scoped commutatorElement in
private lemma map_commutator_subset {F G : Type} [Group F] [Group G] (f : F →* G)
    {x : F} (hx : x ∈ commutator F) : f x ∈ commutator G := by
  have hle : commutator F ≤ (commutator G).comap f := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    change f ⁅a, b⁆ ∈ commutator G
    have hcomm : f ⁅a, b⁆ = ⁅f a, f b⁆ := by
      simp [commutatorElement_def, map_mul, map_inv]
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact hle hx

end OMA.S_mo_490784_Proof

theorem OMA.solution : type_of% @OMA.S_mo_490784.main := by
  intro F _ φ hinj hcomm
  letI : Setoid (ℕ × F) := OMA.S_mo_490784_Proof.dirSetoid φ
  let G := Quotient (OMA.S_mo_490784_Proof.dirSetoid φ)
  letI : Group G := OMA.S_mo_490784_Proof.dirGroup φ
  let ι : ℕ → F →* G := fun n =>
    { toFun := fun x => ⟦(n, x)⟧
      map_one' := Quotient.sound ⟨n, le_refl n, Nat.zero_le n, by
        simp [OMA.S_mo_490784_Proof.iter_hom_one]⟩
      map_mul' := fun x y => Quotient.sound ⟨n, le_refl n, by simp [OMA.S_mo_490784_Proof.mulRaw],
        by simp [OMA.S_mo_490784_Proof.mulRaw]⟩ }
  have hcompat : ∀ (n : ℕ) (x : F), ι (n + 1) (φ x) = ι n x := by
    intro n x
    exact Quotient.sound ⟨n + 1, le_refl _, Nat.le_succ n, by simp⟩
  have hsurj : ∀ g : G, ∃ (n : ℕ) (x : F), ι n x = g := by
    intro g
    refine Quotient.inductionOn g fun a => ⟨a.1, a.2, rfl⟩
  have hinj_ι : ∀ n : ℕ, Function.Injective (ι n) := by
    intro n x y hxy
    have hrel : OMA.S_mo_490784_Proof.dirRel φ (n, x) (n, y) := Quotient.exact hxy
    obtain ⟨k, _, _, hk⟩ := hrel
    exact hinj.iterate (k - n) hk
  refine ⟨G, inferInstance, ι, hcompat, hsurj, hinj_ι, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨n, x, rfl⟩ := hsurj g
    rw [← hcompat n x]
    exact OMA.S_mo_490784_Proof.map_commutator_subset (ι (n + 1)) (hcomm x)
  · intro hnt
    obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨⟨ι 0 x, ι 0 y, fun h => hxy (hinj_ι 0 h)⟩⟩
