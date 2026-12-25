import OMAStatements.S_mo_244278
import Mathlib

open CategoryTheory OMA.S_mo_244278

namespace OMA.P_mo_244278

private lemma prevDiff_comm {R : Type u} [CommRing R]
    {CA CB : ℤ → Type v} [∀ i, AddCommGroup (CA i)] [∀ i, Module R (CA i)]
    [∀ i, AddCommGroup (CB i)] [∀ i, Module R (CB i)]
    (dA : ∀ i, CA i →ₗ[R] CA (i + 1)) (dB : ∀ i, CB i →ₗ[R] CB (i + 1))
    (φ : ∀ i, CA i →ₗ[R] CB i)
    (hφ : ∀ i, (dB i).comp (φ i) = (φ (i + 1)).comp (dA i)) (i : ℤ) (x : CA (i - 1)) :
    prevDiff CB dB i (φ (i - 1) x) = φ i (prevDiff CA dA i x) := by
  have haux : ∀ (j k : ℤ) (h : j + 1 = k) (y : CA j),
      prevDiffAux CB h (dB j) (φ j y) = φ k (prevDiffAux CA h (dA j) y) := by
    intro j k h y; subst h
    exact LinearMap.congr_fun (hφ j) y
  exact haux (i - 1) i (sub_add_cancel i 1) x

private noncomputable def hmapFun {R : Type u} [CommRing R] (p : ℤ)
    {CA CB : ℤ → Type v} [∀ i, AddCommGroup (CA i)] [∀ i, Module R (CA i)]
    [∀ i, AddCommGroup (CB i)] [∀ i, Module R (CB i)]
    (dA : ∀ i, CA i →ₗ[R] CA (i + 1)) (dB : ∀ i, CB i →ₗ[R] CB (i + 1))
    (φ : ∀ i, CA i →ₗ[R] CB i)
    (hφ : ∀ i, (dB i).comp (φ i) = (φ (i + 1)).comp (dA i)) :
    Cohom CA dA p →ₗ[R] Cohom CB dB p :=
  let kerMap : LinearMap.ker (dA p) →ₗ[R] LinearMap.ker (dB p) :=
    { toFun := fun x => ⟨φ p x.1, by
        change dB p (φ p x.1) = 0
        have h := LinearMap.congr_fun (hφ p) x.1
        change dB p (φ p x.1) = φ (p + 1) (dA p x.1) at h
        rw [h, show dA p x.1 = 0 from x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (φ p) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (φ p) r x.1) }
  (cohomSub CA dA p).liftQ ((cohomSub CB dB p).mkQ.comp kerMap) (by
    rintro x hx
    change (cohomSub CB dB p).mkQ (kerMap x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (kerMap x).1 ∈ LinearMap.range (prevDiff CB dB p)
    obtain ⟨y, hy⟩ := hx
    refine ⟨φ (p - 1) y, ?_⟩
    exact (prevDiff_comm dA dB φ hφ p y).trans (congrArg (φ p) hy))

end OMA.P_mo_244278

theorem OMA.solution : type_of% @OMA.S_mo_244278.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ CX CY CZ _ _ _ _ _ _ dX dY dZ p
    refine ⟨fun {CA CB} _ _ _ _ dA dB φ hφ => OMA.P_mo_244278.hmapFun p dA dB φ hφ, ?_, ?_⟩
    · intro φ ψ hφ hψ
      apply LinearMap.ext; intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rfl
    · apply LinearMap.ext; intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rfl
  · intro R _ CHX CHY HX HY SHX SHY _ _ _ _ _ _ _ _ _ _ _ _ bqX bqY repX repY fFul fR fHo hbq hrep h
    change repX (bqX.symm (fR h)) = fHo (repY (bqY.symm h))
    have h1 : fR h = bqX (fFul (bqY.symm h)) := by
      rw [hbq, bqY.apply_symm_apply]
    rw [h1, bqX.symm_apply_apply, hrep]
  · intro 𝒞 𝒟 _ _ F T X Y Z f g α
    rw [F.map_comp, Category.assoc]
  · intro X Y _ _ f α c
    classical
    calc ∑ x : X, α (f x) * c x
        = ∑ x : X, (∑ y : Y, if f x = y then α y * c x else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp
      _ = ∑ y : Y, ∑ x : X, (if f x = y then α y * c x else 0) := Finset.sum_comm
      _ = ∑ y : Y, α y * (∑ x : X, if f x = y then c x else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
      _ = ∑ y : Y, α y * (Finsupp.lmapDomain ℤ ℤ f c) y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            change (∑ x : X, if f x = y then c x else 0) = (Finsupp.mapDomain f c) y
            rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => by simp),
              Finsupp.finset_sum_apply]
            simp [Finsupp.single_apply]