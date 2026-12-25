import OMAStatements.S_mo_374278
import Mathlib

open OMA.S_mo_374278

theorem OMA.solution : type_of% @OMA.S_mo_374278.main := by
  have hpart1 : ∀ (k A B C : Type) [Field k]
      [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [Module.Finite k B]
      [AddCommGroup C] [Module k C]
      (f : A →ₗ[k] B) (g : B →ₗ[k] C),
      g.comp f = 0 →
      let H := LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype
      Module.finrank k H + Module.finrank k (LinearMap.range f) +
        Module.finrank k (LinearMap.range g) = Module.finrank k B ∧
      Module.finrank k H ≤ Module.finrank k B ∧
      (Module.finrank k H = Module.finrank k B ↔ f = 0 ∧ g = 0) := by
    intro k A B C _ _ _ _ _ _ _ _ f g hgf
    intro H
    have hle : LinearMap.range f ≤ LinearMap.ker g := by
      rintro _ ⟨a, rfl⟩
      exact congr_arg (fun φ : A →ₗ[k] C => φ a) hgf
    have hcomap_eq : Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
        Module.finrank k (LinearMap.range f) := by
      let e : ((LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[k] LinearMap.range f :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hq : Module.finrank k H +
        Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
        Module.finrank k (LinearMap.ker g) :=
      Submodule.finrank_quotient_add_finrank _
    have hrn : Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.ker g) =
        Module.finrank k B :=
      LinearMap.finrank_range_add_finrank_ker g
    have hsum : Module.finrank k H + Module.finrank k (LinearMap.range f) +
        Module.finrank k (LinearMap.range g) = Module.finrank k B := by
      omega
    have hfin_rg : Module.Finite k (LinearMap.range g) :=
      Module.Finite.of_surjective g.rangeRestrict g.surjective_rangeRestrict
    refine ⟨hsum, by omega, ?_⟩
    constructor
    · intro heq
      have hf0 : Module.finrank k (LinearMap.range f) = 0 := by omega
      have hg0 : Module.finrank k (LinearMap.range g) = 0 := by omega
      have hrf : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp hf0
      have hrg : LinearMap.range g = ⊥ := Submodule.finrank_eq_zero.mp hg0
      exact ⟨LinearMap.range_eq_bot.mp hrf, LinearMap.range_eq_bot.mp hrg⟩
    · rintro ⟨rfl, rfl⟩
      have hf0 : Module.finrank k (LinearMap.range (0 : A →ₗ[k] B)) = 0 := by
        rw [LinearMap.range_zero]; exact finrank_bot k B
      have hg0 : Module.finrank k (LinearMap.range (0 : B →ₗ[k] C)) = 0 := by
        rw [LinearMap.range_zero]; exact finrank_bot k C
      omega
  refine ⟨hpart1, ?_, ?_⟩
  · intro k V _ _ _ _ d hdd
    intro H
    obtain ⟨hsum, hle, hiff⟩ := hpart1 k V V V d d hdd
    have hsum2 : Module.finrank k H + 2 * Module.finrank k (LinearMap.range d) =
        Module.finrank k V := by
      rw [two_mul, ← add_assoc]; exact hsum
    refine ⟨hsum2, hle, by simpa only [and_self] using hiff, ?_⟩
    intro hd
    have hpos : 0 < Module.finrank k (LinearMap.range d) := by
      by_contra h0
      have hz : Module.finrank k (LinearMap.range d) = 0 := by omega
      have hbot : LinearMap.range d = ⊥ := Submodule.finrank_eq_zero.mp hz
      exact hd (LinearMap.range_eq_bot.mp hbot)
    omega
  · intro R hR dimV dimH rankD hdrop hlink
    intro dimEnd
    have hsum_step : ∀ (j : ℕ) (hj : j < R),
        dimH ⟨j, hj⟩ + 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin R => i.val ≤ j), rankD i) =
          dimV ⟨0, hR⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hfilt : Finset.univ.filter (fun i : Fin R => i.val ≤ 0) = {⟨0, hj⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton]
        exact hdrop ⟨0, hj⟩
      | succ j ih =>
        intro hj
        have hj' : j < R := by omega
        have hih := ih hj'
        have hd := hdrop ⟨j + 1, hj⟩
        have hl := hlink ⟨j, hj'⟩ hj
        have hfilt : Finset.univ.filter (fun i : Fin R => i.val ≤ j + 1) =
            insert ⟨j + 1, hj⟩ (Finset.univ.filter (fun i : Fin R => i.val ≤ j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotin : (⟨j + 1, hj⟩ : Fin R) ∉ Finset.univ.filter (fun i : Fin R => i.val ≤ j) := by
          simp
        rw [hfilt, Finset.sum_insert hnotin]
        dsimp only at hl
        linarith
    have htot := hsum_step (R - 1) (by omega)
    have hall : Finset.univ.filter (fun i : Fin R => i.val ≤ R - 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [hall] at htot
    change dimH ⟨R - 1, _⟩ ≤ _ ∧ _ ∧ _
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro heq i
        have h0 : ∑ j : Fin R, rankD j = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      · intro hall0
        have h0 : ∑ j : Fin R, rankD j = 0 :=
          Finset.sum_eq_zero fun i _ => hall0 i
        omega
    · rintro ⟨i, hi⟩
      have hge : 1 ≤ ∑ j : Fin R, rankD j :=
        le_trans hi (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      omega
