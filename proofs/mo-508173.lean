import OMAStatements.S_mo_508173
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Int.Interval

/-!
Disproof of `mo-508173` (Q1):
We take `k = ℚ` and `C = StabFD.FullSubcategory`, the full subcategory of `ℤ ⥤ ModuleCat.{0} ℚ`
consisting of `ℤ`-indexed diagrams of finite-dimensional `ℚ`-vector spaces whose transition maps
are isomorphisms for all sufficiently small and all sufficiently large indices.

Then `C` is an essentially small, Hom-finite, abelian `ℚ`-linear category with enough projectives
and enough injectives, yet `proj C` is NOT equivalent to `inj C`:
- In `proj C`, `P_inf` (constant `ℚ`) admits a nonzero morphism from every nonzero projective `X`
  (since every projective has injective transition maps, hence nonzero limit at `+∞`).
- In `inj C`, for every injective `J` (stabilizing below `a`), the nonzero injective `I (a - 1)`
  (`ℚ` on `n ≤ a - 1`, `0` on `n > a - 1`) satisfies `Subsingleton (I (a - 1) ⟶ J)`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace OMA_P_mo_508173

/-- The object property on `ℤ ⥤ ModuleCat.{0} ℚ` of pointwise finite-dimensional diagrams
whose transition maps stabilize to isomorphisms at `-∞` and `+∞`. -/
def StabFD : ObjectProperty (ℤ ⥤ ModuleCat.{0} ℚ) := fun F =>
  (∀ n : ℤ, Module.Finite ℚ (F.obj n)) ∧
  (∃ a : ℤ, ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (F.map (homOfLE h))) ∧
  (∃ b : ℤ, ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (F.map (homOfLE h)))

abbrev C := StabFD.FullSubcategory

theorem stabFD_of_iso {F G : ℤ ⥤ ModuleCat.{0} ℚ} (e : F ≅ G) (hF : StabFD F) : StabFD G := by
  rcases hF with ⟨hfin, ⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨fun n => Module.Finite.equiv (e.app n).toLinearEquiv, ⟨a, fun m n h hn => ?_⟩,
    ⟨b, fun m n h hm => ?_⟩⟩
  · have : G.map (homOfLE h) = (e.app m).inv ≫ F.map (homOfLE h) ≫ (e.app n).hom := by
      simp [e.inv_hom_id_app_assoc]
    rw [this]
    haveI := ha m n h hn
    infer_instance
  · have : G.map (homOfLE h) = (e.app m).inv ≫ F.map (homOfLE h) ≫ (e.app n).hom := by
      simp [e.inv_hom_id_app_assoc]
    rw [this]
    haveI := hb m n h hm
    infer_instance

instance : StabFD.IsClosedUnderIsomorphisms where
  of_iso e hF := stabFD_of_iso e hF

/-- Helper: iterate `step` `k` times starting at `m`. -/
def mkDiagGo (V : ℤ → ModuleCat.{0} ℚ) (step : ∀ n : ℤ, V n ⟶ V (n + 1)) (m : ℤ) :
    ∀ k : ℕ, V m ⟶ V (m + k)
  | 0 => eqToHom (by congr 1; omega)
  | k + 1 => mkDiagGo V step m k ≫ step (m + k) ≫ eqToHom (by congr 1; omega)

theorem mkDiagGo_add (V : ℤ → ModuleCat.{0} ℚ) (step : ∀ n : ℤ, V n ⟶ V (n + 1))
    (m : ℤ) (k l : ℕ) :
    mkDiagGo V step m (k + l) =
      mkDiagGo V step m k ≫ mkDiagGo V step (m + k) l ≫ eqToHom (by congr 1; omega) := by
  induction l with
  | zero =>
    dsimp [mkDiagGo]
    simp [eqToHom_trans]
  | succ l ih =>
    dsimp [mkDiagGo]
    rw [ih]
    have hstep : ∀ (u v : ℤ) (huv : u = v) (h1 : V (v + 1) = V (u + 1)),
        eqToHom (by rw [huv]) ≫ step v ≫ eqToHom h1 = step u := by
      rintro _ _ rfl h1; simp
    have h23 : eqToHom (by congr 1; omega : V (m + ↑k + ↑l) = V (m + (↑k + ↑l))) ≫
        step (m + (↑k + ↑l)) ≫ eqToHom (by congr 1; omega : V (m + (↑k + ↑l) + 1) = V (m + ↑k + ↑l + 1)) =
        step (m + ↑k + ↑l) := hstep _ _ (by omega) _
    simp only [Category.assoc]
    congr 1; congr 1
    rw [← h23]
    simp only [Category.assoc, eqToHom_trans]

/-- Helper: build a functor `ℤ ⥤ ModuleCat.{0} ℚ` from objects `V : ℤ → ModuleCat.{0} ℚ` and
transition maps `step : ∀ n : ℤ, V n ⟶ V (n + 1)`. -/
def mkDiag (V : ℤ → ModuleCat.{0} ℚ) (step : ∀ n : ℤ, V n ⟶ V (n + 1)) : ℤ ⥤ ModuleCat.{0} ℚ where
  obj := V
  map {m n} h := mkDiagGo V step m (n - m).toNat ≫ eqToHom (by congr 1; have := leOfHom h; omega)
  map_id m := by
    have h0 : (m - m).toNat = 0 := by omega
    have hgo : ∀ (k : ℕ) (hk : k = 0) (heq : V (m + k) = V m),
        mkDiagGo V step m k ≫ eqToHom heq = 𝟙 (V m) := by
      rintro _ rfl heq; simp [mkDiagGo]
    exact hgo (m - m).toNat h0 _
  map_comp {m n p} f g := by
    have hmn : m ≤ n := leOfHom f
    have hnp : n ≤ p := leOfHom g
    have hsum : (p - m).toNat = (n - m).toNat + (p - n).toNat := by omega
    have hgen : ∀ (r : ℕ) (hr : r = (n - m).toNat + (p - n).toNat) (heq : V (m + r) = V p),
        mkDiagGo V step m r ≫ eqToHom heq =
        (mkDiagGo V step m (n - m).toNat ≫ eqToHom (by congr 1; omega)) ≫
        (mkDiagGo V step n (p - n).toNat ≫ eqToHom (by congr 1; omega)) := by
      rintro _ rfl heq
      rw [mkDiagGo_add V step m (n - m).toNat (p - n).toNat]
      have hn : m + ((n - m).toNat : ℤ) = n := by omega
      have hcomm : ∀ (u : ℤ) (hu : u = n) (heq1 : V (u + ↑(p - n).toNat) = V p),
          mkDiagGo V step u (p - n).toNat ≫ eqToHom heq1 =
          eqToHom (by rw [hu]) ≫ mkDiagGo V step n (p - n).toNat ≫ eqToHom (by congr 1; omega) := by
        rintro _ rfl heq1; simp
      simp only [Category.assoc, eqToHom_trans]
      rw [hcomm (m + ↑(n - m).toNat) hn _]
    exact hgen (p - m).toNat hsum _

theorem mkDiag_map_succ (V : ℤ → ModuleCat.{0} ℚ) (step : ∀ n : ℤ, V n ⟶ V (n + 1)) (n : ℤ) :
    (mkDiag V step).map (homOfLE (show n ≤ n + 1 by omega)) = step n := by
  have h1 : (n + 1 - n).toNat = 1 := by omega
  have hgen : ∀ (k : ℕ) (hk : k = 1) (heq : V (n + k) = V (n + 1)),
      mkDiagGo V step n k ≫ eqToHom heq = step n := by
    rintro _ rfl heq
    dsimp [mkDiagGo]
    simp
  exact hgen (n + 1 - n).toNat h1 _

/-! ## Abelian & `ℚ`-linear structure on `C = StabFD.FullSubcategory` -/

theorem finite_fin0 : Module.Finite ℚ (Fin 0 → ℚ) :=
  Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] (Fin 0 → ℚ)) (fun _ => ⟨0, Subsingleton.elim _ _⟩)

def zeroDiag : ℤ ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ (Fin 0 → ℚ)
  map _ := 0
  map_id _ := by apply ModuleCat.hom_ext; ext v i; exact i.elim0
  map_comp _ _ := by apply ModuleCat.hom_ext; ext v i; exact i.elim0

instance : StabFD.ContainsZero where
  exists_zero := by
    refine ⟨zeroDiag, ?_, ⟨fun _ => finite_fin0,
      ⟨0, fun _ _ _ _ => ⟨⟨0, by dsimp [zeroDiag]; apply ModuleCat.hom_ext; ext v i; exact i.elim0,
        by dsimp [zeroDiag]; apply ModuleCat.hom_ext; ext v i; exact i.elim0⟩⟩⟩,
      ⟨0, fun _ _ _ _ => ⟨⟨0, by dsimp [zeroDiag]; apply ModuleCat.hom_ext; ext v i; exact i.elim0,
        by dsimp [zeroDiag]; apply ModuleCat.hom_ext; ext v i; exact i.elim0⟩⟩⟩⟩⟩
    rw [IsZero.iff_id_eq_zero]
    ext n : 2
    dsimp [zeroDiag]
    apply ModuleCat.hom_ext; ext v i; exact i.elim0

instance : StabFD.IsClosedUnderFiniteProducts := by
  refine ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape fun J _ => ?_
  have : Fintype J := Fintype.ofFinite J
  refine ⟨?_⟩
  rintro P ⟨hP⟩
  let F := hP.diag
  have hF : ∀ j, StabFD (F.obj j) := hP.prop_diag_obj
  have hfin : ∀ n : ℤ, Module.Finite ℚ (P.obj n) := fun n => by
    let ev := (evaluation ℤ (ModuleCat.{0} ℚ)).obj n
    have hlim : IsLimit (ev.mapCone hP.cone) := isLimitOfPreserves ev hP.isLimit
    let φ : P.obj n →ₗ[ℚ] (∀ j : J, (F.obj ⟨j⟩).obj n) := {
      toFun := fun v j => ((hP.cone.π.app ⟨j⟩).app n).hom v
      map_add' := fun u v => by ext j; exact map_add _ u v
      map_smul' := fun r v => by ext j; exact map_smul _ r v
    }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let g : ModuleCat.of ℚ ℚ ⟶ P.obj n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (P.obj n) v)
      have hg0 : g = 0 := by
        apply hlim.hom_ext
        rintro ⟨j⟩
        apply ModuleCat.hom_ext
        ext
        have hj : ((hP.cone.π.app ⟨j⟩).app n).hom v = 0 := congrFun hv j
        simp [g]
        exact hj
      have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ P.obj n => t.hom (1 : ℚ)) hg0
      simpa [g] using this
    have : ∀ j : J, Module.Finite ℚ ((F.obj ⟨j⟩).obj n) := fun j => (hF ⟨j⟩).1 n
    exact Module.Finite.of_injective φ hinj
  have ha : ∃ a : ℤ, ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (P.map (homOfLE h)) := by
    choose a_fn ha_fn using fun j : J => (hF ⟨j⟩).2.1
    have hex : ∃ a : ℤ, ∀ j : J, a ≤ a_fn j := by
      by_cases hne : (Finset.univ : Finset J).Nonempty
      · exact ⟨(Finset.univ.image a_fn).min' (hne.image a_fn), fun j =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem a_fn (Finset.mem_univ j))⟩
      · refine ⟨0, fun j => absurd ⟨j, Finset.mem_univ j⟩ hne⟩
    obtain ⟨a, ha_le⟩ := hex
    refine ⟨a, fun m n h hn => ?_⟩
    have hle : ∀ j : J, n ≤ a_fn j := fun j => le_trans hn (ha_le j)
    let evm := (evaluation ℤ (ModuleCat.{0} ℚ)).obj m
    let evn := (evaluation ℤ (ModuleCat.{0} ℚ)).obj n
    have hlm : IsLimit (evm.mapCone hP.cone) := isLimitOfPreserves evm hP.isLimit
    have hln : IsLimit (evn.mapCone hP.cone) := isLimitOfPreserves evn hP.isLimit
    have : ∀ j : Discrete J, IsIso ((F.obj j).map (homOfLE h)) := fun ⟨j⟩ => ha_fn j m n h (hle j)
    let inv_cone : Cone (F ⋙ evm) := {
      pt := P.obj n
      π := {
        app := fun j => (hP.cone.π.app j).app n ≫ inv ((F.obj j).map (homOfLE h))
        naturality := fun {j₁ j₂} u => by
          have : j₁ = j₂ := Discrete.ext (Discrete.eq_of_hom u)
          subst this; simp [Subsingleton.elim u (𝟙 _)]
      }
    }
    refine ⟨⟨hlm.lift inv_cone, ?_, ?_⟩⟩
    · apply hlm.hom_ext; intro j
      have hfac : hlm.lift inv_cone ≫ (hP.cone.π.app j).app m =
          (hP.cone.π.app j).app n ≫ inv ((F.obj j).map (homOfLE h)) := hlm.fac inv_cone j
      have hnat : P.map (homOfLE h) ≫ (hP.cone.π.app j).app n =
          (hP.cone.π.app j).app m ≫ (F.obj j).map (homOfLE h) :=
        (hP.cone.π.app j).naturality (homOfLE h)
      change P.map (homOfLE h) ≫ hlm.lift inv_cone ≫ (hP.cone.π.app j).app m =
        𝟙 (P.obj m) ≫ (hP.cone.π.app j).app m
      rw [hfac, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · apply hln.hom_ext; intro j
      have hfac : hlm.lift inv_cone ≫ (hP.cone.π.app j).app m =
          (hP.cone.π.app j).app n ≫ inv ((F.obj j).map (homOfLE h)) := hlm.fac inv_cone j
      have hnat : P.map (homOfLE h) ≫ (hP.cone.π.app j).app n =
          (hP.cone.π.app j).app m ≫ (F.obj j).map (homOfLE h) :=
        (hP.cone.π.app j).naturality (homOfLE h)
      change (hlm.lift inv_cone ≫ P.map (homOfLE h)) ≫ (hP.cone.π.app j).app n =
        𝟙 (P.obj n) ≫ (hP.cone.π.app j).app n
      rw [Category.assoc, hnat, ← Category.assoc, hfac, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  have hb : ∃ b : ℤ, ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (P.map (homOfLE h)) := by
    choose b_fn hb_fn using fun j : J => (hF ⟨j⟩).2.2
    have hex : ∃ b : ℤ, ∀ j : J, b_fn j ≤ b := by
      by_cases hne : (Finset.univ : Finset J).Nonempty
      · exact ⟨(Finset.univ.image b_fn).max' (hne.image b_fn), fun j =>
          Finset.le_max' _ _ (Finset.mem_image_of_mem b_fn (Finset.mem_univ j))⟩
      · refine ⟨0, fun j => absurd ⟨j, Finset.mem_univ j⟩ hne⟩
    obtain ⟨b, hb_le⟩ := hex
    refine ⟨b, fun m n h hm => ?_⟩
    have hge : ∀ j : J, b_fn j ≤ m := fun j => le_trans (hb_le j) hm
    let evm := (evaluation ℤ (ModuleCat.{0} ℚ)).obj m
    let evn := (evaluation ℤ (ModuleCat.{0} ℚ)).obj n
    have hlm : IsLimit (evm.mapCone hP.cone) := isLimitOfPreserves evm hP.isLimit
    have hln : IsLimit (evn.mapCone hP.cone) := isLimitOfPreserves evn hP.isLimit
    have : ∀ j : Discrete J, IsIso ((F.obj j).map (homOfLE h)) := fun ⟨j⟩ => hb_fn j m n h (hge j)
    let inv_cone : Cone (F ⋙ evm) := {
      pt := P.obj n
      π := {
        app := fun j => (hP.cone.π.app j).app n ≫ inv ((F.obj j).map (homOfLE h))
        naturality := fun {j₁ j₂} u => by
          have : j₁ = j₂ := Discrete.ext (Discrete.eq_of_hom u)
          subst this; simp [Subsingleton.elim u (𝟙 _)]
      }
    }
    refine ⟨⟨hlm.lift inv_cone, ?_, ?_⟩⟩
    · apply hlm.hom_ext; intro j
      have hfac : hlm.lift inv_cone ≫ (hP.cone.π.app j).app m =
          (hP.cone.π.app j).app n ≫ inv ((F.obj j).map (homOfLE h)) := hlm.fac inv_cone j
      have hnat : P.map (homOfLE h) ≫ (hP.cone.π.app j).app n =
          (hP.cone.π.app j).app m ≫ (F.obj j).map (homOfLE h) :=
        (hP.cone.π.app j).naturality (homOfLE h)
      change P.map (homOfLE h) ≫ hlm.lift inv_cone ≫ (hP.cone.π.app j).app m =
        𝟙 (P.obj m) ≫ (hP.cone.π.app j).app m
      rw [hfac, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · apply hln.hom_ext; intro j
      have hfac : hlm.lift inv_cone ≫ (hP.cone.π.app j).app m =
          (hP.cone.π.app j).app n ≫ inv ((F.obj j).map (homOfLE h)) := hlm.fac inv_cone j
      have hnat : P.map (homOfLE h) ≫ (hP.cone.π.app j).app n =
          (hP.cone.π.app j).app m ≫ (F.obj j).map (homOfLE h) :=
        (hP.cone.π.app j).naturality (homOfLE h)
      change (hlm.lift inv_cone ≫ P.map (homOfLE h)) ≫ (hP.cone.π.app j).app n =
        𝟙 (P.obj n) ≫ (hP.cone.π.app j).app n
      rw [Category.assoc, hnat, ← Category.assoc, hfac, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  exact ⟨hfin, ha, hb⟩

instance : StabFD.IsClosedUnderKernels where
  kernels_le := by
    rintro K hK
    rcases hK with @⟨X, Y, f, k, hk, ⟨hX, hY⟩⟩
    have hfin : ∀ n : ℤ, Module.Finite ℚ (k.pt.obj n) := fun n => by
      have : Mono k.ι := mono_of_isLimit_fork hk
      have : Mono (k.ι.app n) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj n).map_mono k.ι
      have hinj : Function.Injective (k.ι.app n).hom := (ModuleCat.mono_iff_injective (k.ι.app n)).mp inferInstance
      have := hX.1 n
      exact Module.Finite.of_injective (k.ι.app n).hom hinj
    have hstab : ∀ {m n : ℤ} (h : m ≤ n),
        IsIso (X.map (homOfLE h)) → IsIso (Y.map (homOfLE h)) → IsIso (k.pt.map (homOfLE h)) := by
      intro m n h _ _
      let evm := (evaluation ℤ (ModuleCat.{0} ℚ)).obj m
      have hlm : IsLimit (evm.mapCone k) := isLimitOfPreserves evm hk
      have h0n : k.ι.app n ≫ f.app n = 0 := by
        rw [← NatTrans.comp_app, KernelFork.condition]; rfl
      have hcomp : (k.ι.app n ≫ inv (X.map (homOfLE h))) ≫ f.app m = 0 := by
        have hcomm : inv (X.map (homOfLE h)) ≫ f.app m = f.app n ≫ inv (Y.map (homOfLE h)) := by
          rw [IsIso.inv_comp_eq, ← Category.assoc, f.naturality (homOfLE h), Category.assoc,
            IsIso.hom_inv_id, Category.comp_id]
        rw [Category.assoc, hcomm, ← Category.assoc, h0n, zero_comp]
      let c_inv : Cone (parallelPair f 0 ⋙ evm) := {
        pt := k.pt.obj n
        π := {
          app := fun j => match j with
            | WalkingParallelPair.zero => k.ι.app n ≫ inv (X.map (homOfLE h))
            | WalkingParallelPair.one => 0
          naturality := fun {j₁ j₂} u => by
            cases u with
            | id => cases j₁ <;> simp
            | left => dsimp [evm]; simp [hcomp]
            | right => dsimp [evm]; simp
        }
      }
      let g : k.pt.obj n ⟶ k.pt.obj m := hlm.lift c_inv
      have hg : g ≫ k.ι.app m = k.ι.app n ≫ inv (X.map (homOfLE h)) :=
        hlm.fac c_inv WalkingParallelPair.zero
      have hmono_k : Mono k.ι := mono_of_isLimit_fork hk
      have hmono_m : Mono (k.ι.app m) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj m).map_mono k.ι
      have hmono_n : Mono (k.ι.app n) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj n).map_mono k.ι
      refine ⟨⟨g, ?_, ?_⟩⟩
      · rw [← cancel_mono (k.ι.app m), Category.assoc, hg, ← Category.assoc,
          k.ι.naturality (homOfLE h), Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [← cancel_mono (k.ι.app n), Category.assoc, k.ι.naturality (homOfLE h), ← Category.assoc,
          hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    rcases hX.2.1 with ⟨aX, haX⟩; rcases hY.2.1 with ⟨aY, haY⟩
    rcases hX.2.2 with ⟨bX, hbX⟩; rcases hY.2.2 with ⟨bY, hbY⟩
    exact ⟨hfin,
      ⟨min aX aY, fun m n h hn => hstab h (haX m n h (le_trans hn (min_le_left _ _)))
        (haY m n h (le_trans hn (min_le_right _ _)))⟩,
      ⟨max bX bY, fun m n h hm => hstab h (hbX m n h (le_trans (le_max_left _ _) hm))
        (hbY m n h (le_trans (le_max_right _ _) hm))⟩⟩

instance : StabFD.IsClosedUnderCokernels where
  cokernels_le := by
    rintro Q hQ
    rcases hQ with @⟨X, Y, f, c, hc, ⟨hX, hY⟩⟩
    have hfin : ∀ n : ℤ, Module.Finite ℚ (c.pt.obj n) := fun n => by
      have : Epi c.π := epi_of_isColimit_cofork hc
      have : Epi (c.π.app n) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj n).map_epi c.π
      have hsurj : Function.Surjective (c.π.app n).hom := (ModuleCat.epi_iff_surjective (c.π.app n)).mp inferInstance
      have := hY.1 n
      exact Module.Finite.of_surjective (c.π.app n).hom hsurj
    have hstab : ∀ {m n : ℤ} (h : m ≤ n),
        IsIso (X.map (homOfLE h)) → IsIso (Y.map (homOfLE h)) → IsIso (c.pt.map (homOfLE h)) := by
      intro m n h _ _
      let evn := (evaluation ℤ (ModuleCat.{0} ℚ)).obj n
      have hcn : IsColimit (evn.mapCocone c) := isColimitOfPreserves evn hc
      have h0m : f.app m ≫ c.π.app m = 0 := by
        rw [← NatTrans.comp_app, CokernelCofork.condition]; rfl
      have hcomp : f.app n ≫ (inv (Y.map (homOfLE h)) ≫ c.π.app m) = 0 := by
        have hcomm : f.app n ≫ inv (Y.map (homOfLE h)) = inv (X.map (homOfLE h)) ≫ f.app m := by
          rw [IsIso.comp_inv_eq, Category.assoc, ← f.naturality (homOfLE h), ← Category.assoc,
            IsIso.inv_hom_id, Category.id_comp]
        rw [← Category.assoc, hcomm, Category.assoc, h0m, comp_zero]
      let c_inv : Cocone (parallelPair f 0 ⋙ evn) := {
        pt := c.pt.obj m
        ι := {
          app := fun j => match j with
            | WalkingParallelPair.zero => 0
            | WalkingParallelPair.one => inv (Y.map (homOfLE h)) ≫ c.π.app m
          naturality := fun {j₁ j₂} u => by
            cases u with
            | id => cases j₁ <;> simp
            | left => dsimp [evn]; simp [hcomp]
            | right => dsimp [evn]; simp
        }
      }
      let g : c.pt.obj n ⟶ c.pt.obj m := hcn.desc c_inv
      have hg : c.π.app n ≫ g = inv (Y.map (homOfLE h)) ≫ c.π.app m :=
        hcn.fac c_inv WalkingParallelPair.one
      have hepi_c : Epi c.π := epi_of_isColimit_cofork hc
      have hepi_m : Epi (c.π.app m) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj m).map_epi c.π
      have hepi_n : Epi (c.π.app n) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj n).map_epi c.π
      refine ⟨⟨g, ?_, ?_⟩⟩
      · rw [← cancel_epi (c.π.app m), ← Category.assoc, ← c.π.naturality (homOfLE h),
          Category.assoc, hg, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
      · rw [← cancel_epi (c.π.app n), ← Category.assoc, hg, Category.assoc,
          ← c.π.naturality (homOfLE h), ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
    rcases hX.2.1 with ⟨aX, haX⟩; rcases hY.2.1 with ⟨aY, haY⟩
    rcases hX.2.2 with ⟨bX, hbX⟩; rcases hY.2.2 with ⟨bY, hbY⟩
    exact ⟨hfin,
      ⟨min aX aY, fun m n h hn => hstab h (haX m n h (le_trans hn (min_le_left _ _)))
        (haY m n h (le_trans hn (min_le_right _ _)))⟩,
      ⟨max bX bY, fun m n h hm => hstab h (hbX m n h (le_trans (le_max_left _ _) hm))
        (hbY m n h (le_trans (le_max_right _ _) hm))⟩⟩

/-! ## `EssentiallySmall.{0} C` and Hom-finiteness -/

/-- Small parameter space in `Type 0` of `ℤ`-indexed diagrams of `Fin (d n) → ℚ`. -/
abbrev SmallCode := Σ (d : ℤ → ℕ), ∀ n : ℤ, (Fin (d n) → ℚ) →ₗ[ℚ] (Fin (d (n + 1)) → ℚ)

def codeToFun (c : SmallCode) : ℤ ⥤ ModuleCat.{0} ℚ :=
  mkDiag (fun n => ModuleCat.of ℚ (Fin (c.1 n) → ℚ)) (fun n => ModuleCat.ofHom (c.2 n))

instance : EssentiallySmall.{0} C := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let S := {c : SmallCode // StabFD (codeToFun c)}
  let f : S → Skeleton C := fun s => Quotient.mk _ ⟨codeToFun s.1, s.2⟩
  refine small_of_surjective (f := f) fun q => ?_
  induction q using Quotient.ind with
  | _ X =>
    haveI : ∀ n : ℤ, Module.Finite ℚ (X.obj.obj n) := X.property.1
    let d : ℤ → ℕ := fun n => Module.finrank ℚ (X.obj.obj n)
    let e : ∀ n : ℤ, (Fin (d n) → ℚ) ≃ₗ[ℚ] X.obj.obj n :=
      fun n => (Module.finBasis ℚ (X.obj.obj n)).equivFun.symm
    let step : ∀ n : ℤ, (Fin (d n) → ℚ) →ₗ[ℚ] (Fin (d (n + 1)) → ℚ) :=
      fun n => (e (n + 1)).symm.toLinearMap.comp ((X.obj.map (homOfLE (by omega))).hom.comp (e n).toLinearMap)
    let c : SmallCode := ⟨d, step⟩
    let e' : ∀ n : ℤ, (codeToFun c).obj n ≅ X.obj.obj n := fun n => (e n).toModuleIso
    have hiso : codeToFun c ≅ X.obj :=
      NatIso.ofComponents e' (fun {m n} h => by
        have hmn : m ≤ n := leOfHom h
        have hheq : h = homOfLE hmn := Subsingleton.elim _ _
        subst hheq
        have hind : ∀ (k : ℕ) (q : ℤ) (hq : m ≤ q) (hk : (q - m).toNat = k),
            (codeToFun c).map (homOfLE hq) ≫ (e' q).hom =
            (e' m).hom ≫ X.obj.map (homOfLE hq) := by
          intro k
          induction k with
          | zero =>
            intro q hq hk
            have hqm : q = m := by omega
            subst hqm
            have : homOfLE hq = 𝟙 q := rfl
            rw [this, (codeToFun c).map_id, X.obj.map_id, Category.id_comp, Category.comp_id]
          | succ k ih =>
            intro q hq hk
            obtain ⟨r, rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q - 1, by omega⟩
            have hq' : m ≤ r := by omega
            have hk' : (r - m).toNat = k := by omega
            have hcomp : homOfLE hq = homOfLE hq' ≫ homOfLE (show r ≤ r + 1 by omega) := Subsingleton.elim _ _
            have hstep : (codeToFun c).map (homOfLE (show r ≤ r + 1 by omega)) ≫ (e' (r + 1)).hom =
                (e' r).hom ≫ X.obj.map (homOfLE (show r ≤ r + 1 by omega)) := by
              change (mkDiag (fun n => ModuleCat.of ℚ (Fin (c.1 n) → ℚ)) (fun n => ModuleCat.ofHom (c.2 n))).map
                (homOfLE (show r ≤ r + 1 by omega)) ≫ (e (r + 1)).toModuleIso.hom =
                (e r).toModuleIso.hom ≫ X.obj.map (homOfLE (show r ≤ r + 1 by omega))
              rw [mkDiag_map_succ]
              apply ModuleCat.hom_ext; ext v
              change ((e (r + 1)) ((e (r + 1)).symm ((X.obj.map (homOfLE (show r ≤ r + 1 by omega))).hom ((e r) v)))) =
                (X.obj.map (homOfLE (show r ≤ r + 1 by omega))).hom ((e r) v)
              exact (e (r + 1)).apply_symm_apply _
            rw [hcomp, (codeToFun c).map_comp, X.obj.map_comp, Category.assoc, hstep, ← Category.assoc,
              ih r hq' hk', Category.assoc]
        exact hind (n - m).toNat n hmn rfl)
    have hstab : StabFD (codeToFun c) := stabFD_of_iso hiso.symm X.property
    refine ⟨⟨c, hstab⟩, Quotient.sound ⟨StabFD.isoMk hiso⟩⟩

theorem hom_finite (X Y : C) : Module.Finite ℚ (X ⟶ Y) := by
  rcases X.property with ⟨hXfin, ⟨aX, haX⟩, ⟨bX, hbX⟩⟩
  rcases Y.property with ⟨hYfin, ⟨aY, haY⟩, ⟨bY, hbY⟩⟩
  let a : ℤ := min (min aX aY) (max bX bY)
  let b : ℤ := max (min aX aY) (max bX bY)
  have hab : a ≤ b := min_le_max
  have haX' : a ≤ aX := le_trans (min_le_left _ _) (min_le_left _ _)
  have haY' : a ≤ aY := le_trans (min_le_left _ _) (min_le_right _ _)
  have hbX' : bX ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbY' : bY ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  let res : (X ⟶ Y) →ₗ[ℚ] (∀ n : Finset.Icc a b, (X.obj.obj n.1 →ₗ[ℚ] Y.obj.obj n.1)) := {
    toFun := fun f n => (f.hom.app n.1).hom
    map_add' := fun f g => by ext n v; rfl
    map_smul' := fun r f => by ext n v; rfl
  }
  have hinj : Function.Injective res := by
    intro f g hfg
    apply ObjectProperty.hom_ext
    ext n : 2
    by_cases hna : n < a
    · have hle : n ≤ a := le_of_lt hna
      have := haX n a hle haX'
      have := haY n a hle haY'
      have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_refl a, hab⟩
      have heq_a : f.hom.app a = g.hom.app a := by
        apply ModuleCat.hom_ext; ext v; exact congrArg (fun h => h ⟨a, ha_mem⟩ v) hfg
      have h1 : f.hom.app n ≫ Y.obj.map (homOfLE hle) = X.obj.map (homOfLE hle) ≫ f.hom.app a :=
        (f.hom.naturality (homOfLE hle)).symm
      have h2 : g.hom.app n ≫ Y.obj.map (homOfLE hle) = X.obj.map (homOfLE hle) ≫ g.hom.app a :=
        (g.hom.naturality (homOfLE hle)).symm
      exact (cancel_mono (Y.obj.map (homOfLE hle))).mp (by rw [h1, h2, heq_a])
    · by_cases hbn : b < n
      · have hle : b ≤ n := le_of_lt hbn
        have := hbX b n hle hbX'
        have := hbY b n hle hbY'
        have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_refl b⟩
        have heq_b : f.hom.app b = g.hom.app b := by
          apply ModuleCat.hom_ext; ext v; exact congrArg (fun h => h ⟨b, hb_mem⟩ v) hfg
        have h1 : X.obj.map (homOfLE hle) ≫ f.hom.app n = f.hom.app b ≫ Y.obj.map (homOfLE hle) :=
          f.hom.naturality (homOfLE hle)
        have h2 : X.obj.map (homOfLE hle) ≫ g.hom.app n = g.hom.app b ≫ Y.obj.map (homOfLE hle) :=
          g.hom.naturality (homOfLE hle)
        exact (cancel_epi (X.obj.map (homOfLE hle))).mp (by rw [h1, h2, heq_b])
      · have hn_mem : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        apply ModuleCat.hom_ext; ext v; exact congrArg (fun h => h ⟨n, hn_mem⟩ v) hfg
  haveI : ∀ n : Finset.Icc a b, Module.Finite ℚ (X.obj.obj n.1 →ₗ[ℚ] Y.obj.obj n.1) := fun n => by
    haveI := hXfin n.1; haveI := hYfin n.1; infer_instance
  exact Module.Finite.of_injective res hinj

/-! ## Indecomposable Projectives `P_inf`, `P m` and Injectives `P_inf`, `I m` -/

/-- The constant diagram `⋯ → ℚ → ℚ → ℚ → ⋯`, which is both projective and injective. -/
def PInfObj : ℤ ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map _ := 𝟙 _

def PInf : C :=
  ⟨PInfObj, ⟨fun _ => by dsimp [PInfObj]; exact Module.Finite.self ℚ,
    ⟨0, fun _ _ _ _ => by dsimp [PInfObj]; infer_instance⟩,
    ⟨0, fun _ _ _ _ => by dsimp [PInfObj]; infer_instance⟩⟩⟩

def toQ {P : Prop} [Decidable P] (h : P) :
    (if P then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (Fin 0 → ℚ)) ⟶ ModuleCat.of ℚ ℚ :=
  eqToHom (if_pos h)

def ofQ {P : Prop} [Decidable P] (h : P) :
    ModuleCat.of ℚ ℚ ⟶ (if P then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (Fin 0 → ℚ)) :=
  eqToHom (if_pos h).symm

theorem subsingleton_if_neg {P : Prop} [Decidable P] (h : ¬ P) :
    Subsingleton ((if P then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (Fin 0 → ℚ) : ModuleCat.{0} ℚ)) := by
  rw [if_neg h]; change Subsingleton (Fin 0 → ℚ); infer_instance

theorem finite_if_Q {P : Prop} [Decidable P] :
    Module.Finite ℚ ((if P then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (Fin 0 → ℚ) : ModuleCat.{0} ℚ)) := by
  by_cases h : P
  · rw [if_pos h]; exact Module.Finite.self ℚ
  · rw [if_neg h]; exact finite_fin0

/-- `P m`: `0` for `n < m`, `ℚ` for `n ≥ m`, with `id` for `n ≥ m`. -/
def PObj (m : ℤ) : ℤ ⥤ ModuleCat.{0} ℚ where
  obj n := if m ≤ n then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (Fin 0 → ℚ)
  map {i j} h :=
    if hi : m ≤ i then
      have hj : m ≤ j := le_trans hi (leOfHom h)
      toQ hi ≫ ofQ hj
    else 0
  map_id i := by
    by_cases hi : m ≤ i
    · simp [hi, toQ, ofQ]
    · simp only [dif_neg hi]
      have := subsingleton_if_neg hi
      apply ModuleCat.hom_ext; ext v; exact Subsingleton.elim _ _
  map_comp {i j k} f g := by
    by_cases hi : m ≤ i
    · have hj : m ≤ j := le_trans hi (leOfHom f)
      have hk : m ≤ k := le_trans hj (leOfHom g)
      simp [hi, hj, hk, toQ, ofQ]
    · simp [hi]

def P (m : ℤ) : C :=
  ⟨PObj m, ⟨
    fun n => finite_if_Q,
    ⟨m - 1, fun i j h hj => by
      have hi : ¬ m ≤ i := by omega
      have hj' : ¬ m ≤ j := by omega
      have hsi : Subsingleton ((PObj m).obj i) := subsingleton_if_neg hi
      have hsj : Subsingleton ((PObj m).obj j) := subsingleton_if_neg hj'
      exact ⟨⟨0, by apply ModuleCat.hom_ext; ext v; exact Subsingleton.elim _ _,
        by apply ModuleCat.hom_ext; ext v; exact Subsingleton.elim _ _⟩⟩⟩,
    ⟨m, fun i j h hi => by
      have hj : m ≤ j := le_trans hi h
      dsimp [PObj]; rw [dif_pos hi]; dsimp [toQ, ofQ]; infer_instance⟩⟩⟩

/-- `I m`: `ℚ` for `n ≤ m`, `0` for `n > m`, with `id` for `n < m`. -/
def IObj (m : ℤ) : ℤ ⥤ ModuleCat.{0} ℚ where
  obj n := if n ≤ m then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (Fin 0 → ℚ)
  map {i j} h :=
    if hj : j ≤ m then
      have hi : i ≤ m := le_trans (leOfHom h) hj
      toQ hi ≫ ofQ hj
    else 0
  map_id i := by
    by_cases hi : i ≤ m
    · simp [hi, toQ, ofQ]
    · simp only [dif_neg hi]
      have := subsingleton_if_neg hi
      apply ModuleCat.hom_ext; ext v; exact Subsingleton.elim _ _
  map_comp {i j k} f g := by
    by_cases hk : k ≤ m
    · have hj : j ≤ m := le_trans (leOfHom g) hk
      have hi : i ≤ m := le_trans (leOfHom f) hj
      simp [hi, hj, hk, toQ, ofQ]
    · simp [hk]

def I (m : ℤ) : C :=
  ⟨IObj m, ⟨
    fun n => finite_if_Q,
    ⟨m, fun i j h hj => by
      have hi : i ≤ m := le_trans h hj
      dsimp [IObj]; rw [dif_pos hj]; dsimp [toQ, ofQ]; infer_instance⟩,
    ⟨m + 1, fun i j h hi => by
      have hi' : ¬ i ≤ m := by omega
      have hj' : ¬ j ≤ m := by omega
      have hsi : Subsingleton ((IObj m).obj i) := subsingleton_if_neg hi'
      have hsj : Subsingleton ((IObj m).obj j) := subsingleton_if_neg hj'
      exact ⟨⟨0, by apply ModuleCat.hom_ext; ext v; exact Subsingleton.elim _ _,
        by apply ModuleCat.hom_ext; ext v; exact Subsingleton.elim _ _⟩⟩⟩⟩⟩

/-- Helper: wrap a linear map between existing `ModuleCat ℚ` objects without introducing `ModuleCat.of ℚ ↑M`. -/
def modHom {M N : ModuleCat.{0} ℚ} (f : M →ₗ[ℚ] N) : M ⟶ N := ModuleCat.ofHom f

@[simp] theorem modHom_hom {M N : ModuleCat.{0} ℚ} (f : M →ₗ[ℚ] N) : (modHom f).hom = f := rfl

/-- Helper: constructing a morphism `PInf ⟶ X` from an element `x : X.obj.obj a` where `X`
stabilizes below `a`. -/
noncomputable def homFromPInf (X : C) (a : ℤ)
    (ha : ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (X.obj.map (homOfLE h)))
    (x : X.obj.obj a) : PInf ⟶ X :=
  StabFD.homMk {
    app := fun n =>
      if hn : n ≤ a then
        haveI := ha n a hn (le_refl a)
        modHom (M := PInf.obj.obj n) (N := X.obj.obj n)
          (LinearMap.toSpanSingleton ℚ (X.obj.obj n) ((inv (X.obj.map (homOfLE hn))).hom x))
      else
        modHom (M := PInf.obj.obj n) (N := X.obj.obj n)
          (LinearMap.toSpanSingleton ℚ (X.obj.obj n) ((X.obj.map (homOfLE (le_of_not_ge hn))).hom x))
    naturality := fun {i j} h => by
      have hij : i ≤ j := leOfHom h
      have hheq : h = homOfLE hij := Subsingleton.elim _ _
      subst hheq
      apply ModuleCat.hom_ext; ext
      dsimp [PInf, PInfObj]
      by_cases hj : j ≤ a
      · have hi : i ≤ a := le_trans hij hj
        simp only [dif_pos hi, dif_pos hj]
        have := ha i a hi (le_refl a)
        have := ha j a hj (le_refl a)
        change (1 : ℚ) • (inv (X.obj.map (homOfLE hj))).hom x =
          (X.obj.map (homOfLE hij)).hom ((1 : ℚ) • (inv (X.obj.map (homOfLE hi))).hom x)
        rw [one_smul, one_smul]
        have hcomp : X.obj.map (homOfLE hi) = X.obj.map (homOfLE hij) ≫ X.obj.map (homOfLE hj) := by
          rw [Subsingleton.elim (homOfLE hi) (homOfLE hij ≫ homOfLE hj), X.obj.map_comp]
        have hinv : inv (X.obj.map (homOfLE hi)) ≫ X.obj.map (homOfLE hij) = inv (X.obj.map (homOfLE hj)) := by
          rw [IsIso.inv_comp_eq, IsIso.eq_comp_inv, ← hcomp]
        exact congrArg (fun f : X.obj.obj a ⟶ X.obj.obj j => f.hom x) hinv.symm
      · by_cases hi : i ≤ a
        · simp only [dif_pos hi, dif_neg hj]
          have := ha i a hi (le_refl a)
          have hja : a ≤ j := le_of_not_ge hj
          change (1 : ℚ) • (X.obj.map (homOfLE hja)).hom x =
            (X.obj.map (homOfLE hij)).hom ((1 : ℚ) • (inv (X.obj.map (homOfLE hi))).hom x)
          rw [one_smul, one_smul]
          have hcomp : X.obj.map (homOfLE hij) = X.obj.map (homOfLE hi) ≫ X.obj.map (homOfLE hja) := by
            rw [Subsingleton.elim (homOfLE hij) (homOfLE hi ≫ homOfLE hja), X.obj.map_comp]
          have heq : inv (X.obj.map (homOfLE hi)) ≫ X.obj.map (homOfLE hij) = X.obj.map (homOfLE hja) := by
            rw [hcomp, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
          exact congrArg (fun f : X.obj.obj a ⟶ X.obj.obj j => f.hom x) heq.symm
        · simp only [dif_neg hi, dif_neg hj]
          have hai : a ≤ i := le_of_not_ge hi
          have haj : a ≤ j := le_of_not_ge hj
          change (1 : ℚ) • (X.obj.map (homOfLE haj)).hom x =
            (X.obj.map (homOfLE hij)).hom ((1 : ℚ) • (X.obj.map (homOfLE hai)).hom x)
          rw [one_smul, one_smul]
          have hcomp : X.obj.map (homOfLE haj) = X.obj.map (homOfLE hai) ≫ X.obj.map (homOfLE hij) := by
            rw [Subsingleton.elim (homOfLE haj) (homOfLE hai ≫ homOfLE hij), X.obj.map_comp]
          exact congrArg (fun f : X.obj.obj a ⟶ X.obj.obj j => f.hom x) hcomp
  }

/-- Helper: constructing a morphism `P m ⟶ X` from an element `x : X.obj.obj m`. -/
def homFromP (m : ℤ) (X : C) (x : X.obj.obj m) : P m ⟶ X :=
  StabFD.homMk {
    app := fun n =>
      if hn : m ≤ n then
        toQ hn ≫
          modHom (M := ModuleCat.of ℚ ℚ) (N := X.obj.obj n)
            (LinearMap.toSpanSingleton ℚ (X.obj.obj n) ((X.obj.map (homOfLE hn)).hom x))
      else 0
    naturality := fun {i j} h => by
      have hij : i ≤ j := leOfHom h
      have hheq : h = homOfLE hij := Subsingleton.elim _ _
      subst hheq
      by_cases hi : m ≤ i
      · have hj : m ≤ j := le_trans hi hij
        apply ModuleCat.hom_ext; ext v
        have h1 : (P m).obj.map (homOfLE hij) = toQ hi ≫ ofQ hj := by
          dsimp [P, PObj]; rw [dif_pos hi]
        rw [h1, dif_pos hi, dif_pos hj]
        change ((toQ hj).hom ((ofQ hj).hom ((toQ hi).hom v))) • ((X.obj.map (homOfLE hj)).hom x) =
          (X.obj.map (homOfLE hij)).hom (((toQ hi).hom v) • ((X.obj.map (homOfLE hi)).hom x))
        have hcancel : (toQ hj).hom ((ofQ hj).hom ((toQ hi).hom v)) = (toQ hi).hom v := by
          have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom ((toQ hi).hom v))
            (show ofQ hj ≫ toQ hj = 𝟙 _ by simp [ofQ, toQ])
          simpa using this
        rw [hcancel, map_smul]
        congr 1
        have hcomp : X.obj.map (homOfLE hj) = X.obj.map (homOfLE hi) ≫ X.obj.map (homOfLE hij) := by
          rw [Subsingleton.elim (homOfLE hj) (homOfLE hi ≫ homOfLE hij), X.obj.map_comp]
        exact congrArg (fun f : X.obj.obj m ⟶ X.obj.obj j => f.hom x) hcomp
      · have h1 : (P m).obj.map (homOfLE hij) = 0 := by
          dsimp [P, PObj]; rw [dif_neg hi]; rfl
        rw [h1, zero_comp, dif_neg hi, zero_comp]
  }

/-- Helper: constructing a morphism `X ⟶ PInf` from a functional `φ : X.obj.obj b →ₗ[ℚ] ℚ`
where `X` stabilizes above `b`. -/
noncomputable def homToPInf (X : C) (b : ℤ)
    (hb : ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (X.obj.map (homOfLE h)))
    (φ : X.obj.obj b →ₗ[ℚ] ℚ) : X ⟶ PInf :=
  StabFD.homMk {
    app := fun n =>
      if hn : n ≤ b then
        X.obj.map (homOfLE hn) ≫ modHom (M := X.obj.obj b) (N := PInf.obj.obj n) φ
      else
        let hbn : b ≤ n := le_of_not_ge hn
        haveI := hb b n hbn (le_refl b)
        inv (X.obj.map (homOfLE hbn)) ≫ modHom (M := X.obj.obj b) (N := PInf.obj.obj n) φ
    naturality := fun {i j} h => by
      have hij : i ≤ j := leOfHom h
      have hheq : h = homOfLE hij := Subsingleton.elim _ _
      subst hheq
      dsimp [PInf, PInfObj]
      rw [Category.comp_id]
      by_cases hj : j ≤ b
      · have hi : i ≤ b := le_trans hij hj
        simp only [dif_pos hi, dif_pos hj, ← Category.assoc]
        have hcomp : X.obj.map (homOfLE hij) ≫ X.obj.map (homOfLE hj) = X.obj.map (homOfLE hi) := by
          rw [← X.obj.map_comp, Subsingleton.elim (homOfLE hij ≫ homOfLE hj) (homOfLE hi)]
        rw [hcomp]
      · by_cases hi : i ≤ b
        · simp only [dif_pos hi, dif_neg hj]
          have hbj : b ≤ j := le_of_not_ge hj
          have := hb b j hbj (le_refl b)
          have hcomp : X.obj.map (homOfLE hij) = X.obj.map (homOfLE hi) ≫ X.obj.map (homOfLE hbj) := by
            rw [Subsingleton.elim (homOfLE hij) (homOfLE hi ≫ homOfLE hbj), X.obj.map_comp]
          rw [hcomp, Category.assoc, IsIso.hom_inv_id_assoc]
        · simp only [dif_neg hi, dif_neg hj, ← Category.assoc]
          have hbi : b ≤ i := le_of_not_ge hi
          have hbj : b ≤ j := le_of_not_ge hj
          have := hb b i hbi (le_refl b)
          have := hb b j hbj (le_refl b)
          have hcomp : X.obj.map (homOfLE hbj) = X.obj.map (homOfLE hbi) ≫ X.obj.map (homOfLE hij) := by
            rw [Subsingleton.elim (homOfLE hbj) (homOfLE hbi ≫ homOfLE hij), X.obj.map_comp]
          have hinv : X.obj.map (homOfLE hij) ≫ inv (X.obj.map (homOfLE hbj)) = inv (X.obj.map (homOfLE hbi)) := by
            rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp, hcomp]
          rw [hinv]
  }

/-- Helper: constructing a morphism `X ⟶ I m` from a functional `φ : X.obj.obj m →ₗ[ℚ] ℚ`. -/
def homToI (m : ℤ) (X : C) (φ : X.obj.obj m →ₗ[ℚ] ℚ) : X ⟶ I m :=
  StabFD.homMk {
    app := fun n =>
      if hn : n ≤ m then
        X.obj.map (homOfLE hn) ≫ modHom (M := X.obj.obj m) (N := ModuleCat.of ℚ ℚ) φ ≫ ofQ hn
      else 0
    naturality := fun {i j} h => by
      have hij : i ≤ j := leOfHom h
      have hheq : h = homOfLE hij := Subsingleton.elim _ _
      subst hheq
      by_cases hj : j ≤ m
      · have hi : i ≤ m := le_trans hij hj
        apply ModuleCat.hom_ext; ext v
        have h1 : (I m).obj.map (homOfLE hij) = toQ hi ≫ ofQ hj := by
          dsimp [I, IObj]; rw [dif_pos hj]
        rw [h1, dif_pos hi, dif_pos hj]
        change (ofQ hj).hom (φ ((X.obj.map (homOfLE hj)).hom ((X.obj.map (homOfLE hij)).hom v))) =
          (ofQ hj).hom ((toQ hi).hom ((ofQ hi).hom (φ ((X.obj.map (homOfLE hi)).hom v))))
        have hcancel : (toQ hi).hom ((ofQ hi).hom (φ ((X.obj.map (homOfLE hi)).hom v))) =
            φ ((X.obj.map (homOfLE hi)).hom v) := by
          have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ =>
            t.hom (φ ((X.obj.map (homOfLE hi)).hom v)))
            (show ofQ hi ≫ toQ hi = 𝟙 _ by simp [ofQ, toQ])
          simpa using this
        rw [hcancel]
        congr 2
        have hcomp : X.obj.map (homOfLE hij) ≫ X.obj.map (homOfLE hj) = X.obj.map (homOfLE hi) := by
          rw [← X.obj.map_comp, Subsingleton.elim (homOfLE hij ≫ homOfLE hj) (homOfLE hi)]
        exact congrArg (fun f : X.obj.obj i ⟶ X.obj.obj m => f.hom v) hcomp
      · have h1 : (I m).obj.map (homOfLE hij) = 0 := by
          dsimp [I, IObj]; rw [dif_neg hj]; rfl
        rw [h1, comp_zero, dif_neg hj, comp_zero]
  }

/-- Helper: `Epi` in `C` means pointwise surjective. -/
theorem epi_app_surjective {X Y : C} (g : X ⟶ Y) [Epi g] (n : ℤ) :
    Function.Surjective (g.hom.app n).hom := by
  have : Epi g.hom :=
    (ObjectProperty.preservesEpimorphisms_ι_of_isNormalMonoCategory StabFD).preserves g
  have : Epi (g.hom.app n) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj n).map_epi g.hom
  exact (ModuleCat.epi_iff_surjective (g.hom.app n)).mp inferInstance

/-- Helper: `Mono` in `C` means pointwise injective. -/
theorem mono_app_injective {X Y : C} (g : X ⟶ Y) [Mono g] (n : ℤ) :
    Function.Injective (g.hom.app n).hom := by
  have : Mono g.hom :=
    (ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory StabFD).preserves g
  have : Mono (g.hom.app n) := ((evaluation ℤ (ModuleCat.{0} ℚ)).obj n).map_mono g.hom
  exact (ModuleCat.mono_iff_injective (g.hom.app n)).mp inferInstance

/-- Helper: pointwise surjective implies `Epi` in `C`. -/
theorem epi_of_app_surjective {X Y : C} (g : X ⟶ Y)
    (hsurj : ∀ n : ℤ, Function.Surjective (g.hom.app n).hom) : Epi g where
  left_cancellation {Z} u v huv := by
    apply ObjectProperty.hom_ext
    ext n y
    obtain ⟨x, rfl⟩ := hsurj n y
    exact congrArg (fun t : X ⟶ Z => (t.hom.app n).hom x) huv

/-- Helper: pointwise injective implies `Mono` in `C`. -/
theorem mono_of_app_injective {X Y : C} (g : X ⟶ Y)
    (hinj : ∀ n : ℤ, Function.Injective (g.hom.app n).hom) : Mono g where
  right_cancellation {Z} u v huv := by
    apply ObjectProperty.hom_ext
    ext n z
    exact hinj n (congrArg (fun t : Z ⟶ Y => (t.hom.app n).hom z) huv)

theorem PInf_projective : Projective PInf where
  factors {X Y} f g _ := by
    rcases X.property.2.1 with ⟨aX, haX⟩
    rcases Y.property.2.1 with ⟨aY, haY⟩
    let a := min aX aY
    have haX' : ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (X.obj.map (homOfLE h)) :=
      fun m n h hn => haX m n h (le_trans hn (min_le_left _ _))
    have haY' : ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (Y.obj.map (homOfLE h)) :=
      fun m n h hn => haY m n h (le_trans hn (min_le_right _ _))
    obtain ⟨x, hx⟩ := epi_app_surjective g a ((f.hom.app a).hom (show PInf.obj.obj a from (1 : ℚ)))
    refine ⟨homFromPInf X a haX' x, ?_⟩
    apply ObjectProperty.hom_ext
    ext n : 2
    apply ModuleCat.hom_ext; ext
    dsimp [homFromPInf]
    by_cases hn : n ≤ a
    · simp only [dif_pos hn]
      have := haX' n a hn (le_refl a)
      have := haY' n a hn (le_refl a)
      change (g.hom.app n).hom ((1 : ℚ) • (inv (X.obj.map (homOfLE hn))).hom x) =
        (f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ))
      rw [one_smul]
      have hcomm : inv (X.obj.map (homOfLE hn)) ≫ g.hom.app n = g.hom.app a ≫ inv (Y.obj.map (homOfLE hn)) := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, g.hom.naturality (homOfLE hn), Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      have h1 : (g.hom.app n).hom ((inv (X.obj.map (homOfLE hn))).hom x) =
          (inv (Y.obj.map (homOfLE hn))).hom ((f.hom.app a).hom (show PInf.obj.obj a from (1 : ℚ))) := by
        have := congrArg (fun t : X.obj.obj a ⟶ Y.obj.obj n => t.hom x) hcomm
        simpa [hx] using this
      have h2 : (f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ)) =
          (inv (Y.obj.map (homOfLE hn))).hom ((f.hom.app a).hom (show PInf.obj.obj a from (1 : ℚ))) := by
        have hnat := congrArg (fun t : PInf.obj.obj n ⟶ Y.obj.obj a =>
          (inv (Y.obj.map (homOfLE hn))).hom (t.hom (show PInf.obj.obj n from (1 : ℚ))))
          (f.hom.naturality (homOfLE hn))
        have hcancel := congrArg (fun t : Y.obj.obj n ⟶ Y.obj.obj n =>
          t.hom ((f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ))))
          (IsIso.hom_inv_id (Y.obj.map (homOfLE hn)))
        change (inv (Y.obj.map (homOfLE hn))).hom ((f.hom.app a).hom (show PInf.obj.obj a from (1 : ℚ))) =
          (inv (Y.obj.map (homOfLE hn))).hom ((Y.obj.map (homOfLE hn)).hom ((f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ)))) at hnat
        change (inv (Y.obj.map (homOfLE hn))).hom ((Y.obj.map (homOfLE hn)).hom ((f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ)))) =
          (f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ)) at hcancel
        exact (hnat.trans hcancel).symm
      rw [h1, ← h2]
    · simp only [dif_neg hn]
      have han : a ≤ n := le_of_not_ge hn
      change (g.hom.app n).hom ((1 : ℚ) • (X.obj.map (homOfLE han)).hom x) =
        (f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ))
      rw [one_smul]
      have hcomm : X.obj.map (homOfLE han) ≫ g.hom.app n = g.hom.app a ≫ Y.obj.map (homOfLE han) :=
        g.hom.naturality (homOfLE han)
      have h1 : (g.hom.app n).hom ((X.obj.map (homOfLE han)).hom x) =
          (Y.obj.map (homOfLE han)).hom ((f.hom.app a).hom (show PInf.obj.obj a from (1 : ℚ))) := by
        have := congrArg (fun t : X.obj.obj a ⟶ Y.obj.obj n => t.hom x) hcomm
        simpa [hx] using this
      have h2 : (f.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ)) =
          (Y.obj.map (homOfLE han)).hom ((f.hom.app a).hom (show PInf.obj.obj a from (1 : ℚ))) := by
        have hf := f.hom.naturality (homOfLE han)
        exact congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ Y.obj.obj n => t.hom (1 : ℚ)) (by simpa [PInf, PInfObj] using hf)
      rw [h1, ← h2]

theorem P_projective (m : ℤ) : Projective (P m) where
  factors {X Y} f g _ := by
    let one_m : (P m).obj.obj m := (ofQ (le_refl m)).hom (1 : ℚ)
    obtain ⟨x, hx⟩ := epi_app_surjective g m ((f.hom.app m).hom one_m)
    refine ⟨homFromP m X x, ?_⟩
    apply ObjectProperty.hom_ext
    ext n : 2
    apply ModuleCat.hom_ext; ext v
    by_cases hn : m ≤ n
    · dsimp [homFromP]
      simp only [dif_pos hn]
      change (g.hom.app n).hom (((toQ hn).hom v) • ((X.obj.map (homOfLE hn)).hom x)) = (f.hom.app n).hom v
      rw [map_smul]
      have hcomm : X.obj.map (homOfLE hn) ≫ g.hom.app n = g.hom.app m ≫ Y.obj.map (homOfLE hn) :=
        g.hom.naturality (homOfLE hn)
      have h1 : (g.hom.app n).hom ((X.obj.map (homOfLE hn)).hom x) =
          (Y.obj.map (homOfLE hn)).hom ((f.hom.app m).hom one_m) := by
        have := congrArg (fun t : X.obj.obj m ⟶ Y.obj.obj n => t.hom x) hcomm
        simpa [hx] using this
      rw [h1]
      have hf : (f.hom.app n).hom ((ofQ hn).hom (1 : ℚ)) =
          (Y.obj.map (homOfLE hn)).hom ((f.hom.app m).hom one_m) := by
        have hnat := congrArg (fun t : (P m).obj.obj m ⟶ Y.obj.obj n => t.hom one_m)
          (f.hom.naturality (homOfLE hn))
        dsimp [P, PObj, one_m] at hnat ⊢
        simp only [dif_pos (le_refl m), Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        have heq : (toQ (le_refl m)).hom ((ofQ (le_refl m)).hom (1 : ℚ)) = (1 : ℚ) := by
          have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ))
            (show ofQ (le_refl m) ≫ toQ (le_refl m) = 𝟙 _ by simp [ofQ, toQ])
          simpa using this
        change (f.hom.app n).hom ((ofQ hn).hom ((toQ (le_refl m)).hom ((ofQ (le_refl m)).hom (1 : ℚ)))) =
          (Y.obj.map (homOfLE hn)).hom ((f.hom.app m).hom one_m) at hnat
        rw [heq] at hnat
        exact hnat
      rw [← hf]
      have hsmul := (f.hom.app n).hom.map_smul ((toQ hn).hom v) ((ofQ hn).hom (1 : ℚ))
      rw [← hsmul]
      congr 1
      have hv : ((toQ hn).hom v) • (ofQ hn).hom (1 : ℚ) = v := by
        rw [← map_smul, smul_eq_mul, mul_one]
        have hcancel := congrArg (fun t : (P m).obj.obj n ⟶ (P m).obj.obj n => t.hom v)
          (show toQ hn ≫ ofQ hn = 𝟙 _ by simp [toQ, ofQ])
        change (ofQ hn).hom ((toQ hn).hom v) = v at hcancel
        exact hcancel
      exact hv
    · haveI : Subsingleton ((P m).obj.obj n) := subsingleton_if_neg hn
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv; simp

/-- Helper: extending a `ℚ`-linear map along an injective `ℚ`-linear map. -/
theorem linearMap_extend {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (g : V →ₗ[ℚ] W) (hg : Function.Injective g) (f : V →ₗ[ℚ] ℚ) :
    ∃ φ : W →ₗ[ℚ] ℚ, φ.comp g = f := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range g)
  let p := Submodule.projectionOnto (LinearMap.range g) K hK
  let e : V ≃ₗ[ℚ] LinearMap.range g := LinearEquiv.ofInjective g hg
  refine ⟨f.comp (e.symm.toLinearMap.comp p), ?_⟩
  ext v
  simp only [LinearMap.comp_apply]
  have hp : p (g v) = ⟨g v, ⟨v, rfl⟩⟩ := Submodule.projectionOnto_apply_left hK ⟨g v, ⟨v, rfl⟩⟩
  rw [hp]
  exact congrArg f (e.symm_apply_apply v)

theorem PInf_injective : Injective PInf where
  factors {X Y} f g _ := by
    rcases X.property.2.2 with ⟨bX, hbX⟩
    rcases Y.property.2.2 with ⟨bY, hbY⟩
    let b := max bX bY
    have hbX' : ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (X.obj.map (homOfLE h)) :=
      fun m n h hm => hbX m n h (le_trans (le_max_left _ _) hm)
    have hbY' : ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (Y.obj.map (homOfLE h)) :=
      fun m n h hm => hbY m n h (le_trans (le_max_right _ _) hm)
    obtain ⟨φ, hφ⟩ := linearMap_extend (g.hom.app b).hom (mono_app_injective g b) (f.hom.app b).hom
    refine ⟨homToPInf Y b hbY' φ, ?_⟩
    apply ObjectProperty.hom_ext
    ext n : 2
    apply ModuleCat.hom_ext; ext x
    dsimp [homToPInf]
    by_cases hn : n ≤ b
    · simp only [dif_pos hn]
      change φ ((Y.obj.map (homOfLE hn)).hom ((g.hom.app n).hom x)) = (f.hom.app n).hom x
      have hcomm : (Y.obj.map (homOfLE hn)).hom ((g.hom.app n).hom x) =
          (g.hom.app b).hom ((X.obj.map (homOfLE hn)).hom x) :=
        congrArg (fun t : X.obj.obj n ⟶ Y.obj.obj b => t.hom x) (g.hom.naturality (homOfLE hn)).symm
      have hφx := congrArg (fun t : X.obj.obj b →ₗ[ℚ] ℚ => t ((X.obj.map (homOfLE hn)).hom x)) hφ
      simp only [LinearMap.comp_apply] at hφx
      rw [hcomm, hφx]
      have hnat := congrArg (fun t : X.obj.obj n ⟶ ModuleCat.of ℚ ℚ => t.hom x) (f.hom.naturality (homOfLE hn))
      change (f.hom.app b).hom ((X.obj.map (homOfLE hn)).hom x) = (f.hom.app n).hom x at hnat
      exact hnat
    · simp only [dif_neg hn]
      have hbn : b ≤ n := le_of_not_ge hn
      have := hbX' b n hbn (le_refl b)
      have := hbY' b n hbn (le_refl b)
      change φ ((inv (Y.obj.map (homOfLE hbn))).hom ((g.hom.app n).hom x)) = (f.hom.app n).hom x
      have hcomm : g.hom.app n ≫ inv (Y.obj.map (homOfLE hbn)) = inv (X.obj.map (homOfLE hbn)) ≫ g.hom.app b := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← g.hom.naturality (homOfLE hbn), ← Category.assoc,
          IsIso.inv_hom_id, Category.id_comp]
      have h1 : (inv (Y.obj.map (homOfLE hbn))).hom ((g.hom.app n).hom x) =
          (g.hom.app b).hom ((inv (X.obj.map (homOfLE hbn))).hom x) :=
        congrArg (fun t : X.obj.obj n ⟶ Y.obj.obj b => t.hom x) hcomm
      have hφx := congrArg (fun t : X.obj.obj b →ₗ[ℚ] ℚ => t ((inv (X.obj.map (homOfLE hbn))).hom x)) hφ
      simp only [LinearMap.comp_apply] at hφx
      rw [h1, hφx]
      have hnat := congrArg (fun t : X.obj.obj b ⟶ PInf.obj.obj n =>
        t.hom ((inv (X.obj.map (homOfLE hbn))).hom x)) (f.hom.naturality (homOfLE hbn))
      have hcancel := congrArg (fun t : X.obj.obj n ⟶ X.obj.obj n => t.hom x)
        (IsIso.inv_hom_id (X.obj.map (homOfLE hbn)))
      change (f.hom.app n).hom ((X.obj.map (homOfLE hbn)).hom ((inv (X.obj.map (homOfLE hbn))).hom x)) =
        (f.hom.app b).hom ((inv (X.obj.map (homOfLE hbn))).hom x) at hnat
      change (X.obj.map (homOfLE hbn)).hom ((inv (X.obj.map (homOfLE hbn))).hom x) = x at hcancel
      rw [hcancel] at hnat
      exact hnat.symm

theorem I_injective (m : ℤ) : Injective (I m) where
  factors {X Y} f g _ := by
    let f_m : X.obj.obj m →ₗ[ℚ] ℚ := (f.hom.app m ≫ toQ (le_refl m)).hom
    obtain ⟨φ, hφ⟩ := linearMap_extend (g.hom.app m).hom (mono_app_injective g m) f_m
    refine ⟨homToI m Y φ, ?_⟩
    apply ObjectProperty.hom_ext
    ext n : 2
    apply ModuleCat.hom_ext; ext x
    by_cases hn : n ≤ m
    · dsimp [homToI]
      simp only [dif_pos hn]
      change (ofQ hn).hom (φ ((Y.obj.map (homOfLE hn)).hom ((g.hom.app n).hom x))) = (f.hom.app n).hom x
      have hcomm : (Y.obj.map (homOfLE hn)).hom ((g.hom.app n).hom x) =
          (g.hom.app m).hom ((X.obj.map (homOfLE hn)).hom x) :=
        congrArg (fun t : X.obj.obj n ⟶ Y.obj.obj m => t.hom x) (g.hom.naturality (homOfLE hn)).symm
      have hφx := congrArg (fun t : X.obj.obj m →ₗ[ℚ] ℚ => t ((X.obj.map (homOfLE hn)).hom x)) hφ
      simp only [LinearMap.comp_apply] at hφx
      rw [hcomm, hφx]
      dsimp [f_m]
      have hnat := congrArg (fun t : X.obj.obj n ⟶ (I m).obj.obj m => (toQ (le_refl m)).hom (t.hom x))
        (f.hom.naturality (homOfLE hn))
      have hmap : (I m).obj.map (homOfLE hn) = toQ hn ≫ ofQ (le_refl m) := by
        dsimp [I, IObj]; rw [dif_pos (le_refl m)]
      rw [hmap] at hnat
      change (toQ (le_refl m)).hom ((f.hom.app m).hom ((X.obj.map (homOfLE hn)).hom x)) =
        (toQ (le_refl m)).hom ((ofQ (le_refl m)).hom ((toQ hn).hom ((f.hom.app n).hom x))) at hnat
      have hcancel1 : (toQ (le_refl m)).hom ((ofQ (le_refl m)).hom ((toQ hn).hom ((f.hom.app n).hom x))) =
          (toQ hn).hom ((f.hom.app n).hom x) := by
        have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ =>
          t.hom ((toQ hn).hom ((f.hom.app n).hom x)))
          (show ofQ (le_refl m) ≫ toQ (le_refl m) = 𝟙 _ by simp [ofQ, toQ])
        simpa using this
      rw [hcancel1] at hnat
      change (ofQ hn).hom ((toQ (le_refl m)).hom ((f.hom.app m).hom ((X.obj.map (homOfLE hn)).hom x))) =
        (f.hom.app n).hom x
      rw [hnat]
      have hcancel2 := congrArg (fun t : (I m).obj.obj n ⟶ (I m).obj.obj n => t.hom ((f.hom.app n).hom x))
        (show toQ hn ≫ ofQ hn = 𝟙 _ by simp [toQ, ofQ])
      change (ofQ hn).hom ((toQ hn).hom ((f.hom.app n).hom x)) = (f.hom.app n).hom x at hcancel2
      exact hcancel2
    · haveI : Subsingleton ((I m).obj.obj n) := subsingleton_if_neg hn
      exact Subsingleton.elim _ _

/-! ## `EnoughProjectives C` and `EnoughInjectives C` -/

instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

/-- A finite biproduct of projectives is projective. -/
theorem projective_biproduct {ι : Type} [Fintype ι] (F : ι → C) [∀ i, Projective (F i)] :
    Projective (⨁ F) where
  factors {Y X} f g _ := by
    choose h hh using fun i => Projective.factors (biproduct.ι F i ≫ f) g
    refine ⟨biproduct.desc h, ?_⟩
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc, hh i]

/-- A finite biproduct of injectives is injective. -/
theorem injective_biproduct {ι : Type} [Fintype ι] (F : ι → C) [∀ i, Injective (F i)] :
    Injective (⨁ F) where
  factors {X Y} f g _ := by
    choose h hh using fun i => Injective.factors (f ≫ biproduct.π F i) g
    refine ⟨biproduct.lift h, ?_⟩
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, biproduct.lift_π, hh i]

/-- Helper: transition maps of `PInf` and `P m` are pointwise injective. -/
theorem PInf_map_injective {i j : ℤ} (h : i ≤ j) :
    Function.Injective (PInf.obj.map (homOfLE h)).hom := fun _ _ hxy => hxy

theorem P_map_injective (m : ℤ) {i j : ℤ} (h : i ≤ j) :
    Function.Injective ((P m).obj.map (homOfLE h)).hom := by
  by_cases hi : m ≤ i
  · have hj : m ≤ j := le_trans hi h
    have : IsIso ((P m).obj.map (homOfLE h)) := by
      dsimp [P, PObj]; rw [dif_pos hi]; dsimp [toQ, ofQ]; infer_instance
    exact (ModuleCat.mono_iff_injective ((P m).obj.map (homOfLE h))).mp inferInstance
  · haveI : Subsingleton ((P m).obj.obj i) := subsingleton_if_neg hi
    intro x y _; exact Subsingleton.elim x y

/-- Helper: if a family `F : ι → C` has pointwise injective transition maps, so does `⨁ F`. -/
theorem biproduct_map_injective {ι : Type} [Fintype ι] (F : ι → C)
    (hinj : ∀ (k : ι) {i j : ℤ} (h : i ≤ j), Function.Injective ((F k).obj.map (homOfLE h)).hom)
    {i j : ℤ} (h : i ≤ j) :
    Function.Injective ((⨁ F).obj.map (homOfLE h)).hom := by
  intro x y hxy
  -- Show x - y = 0 using biproduct projections
  suffices h0 : ∀ v : (⨁ F).obj.obj i, ((⨁ F).obj.map (homOfLE h)).hom v = 0 → v = 0 by
    exact sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, hxy, sub_self]))
  intro v hv
  have hpi : ∀ k : ι, ((biproduct.π F k).hom.app i).hom v = 0 := fun k => by
    apply hinj k h
    rw [map_zero]
    have hnat := congrArg (fun t : (⨁ F).obj.obj i ⟶ (F k).obj.obj j => t.hom v)
      ((biproduct.π F k).hom.naturality (homOfLE h))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [← hnat, hv, map_zero]
  -- In any additive category, ∑ k, π k ≫ ι k = 𝟙 (⨁ F)
  have hsum : ∑ k : ι, biproduct.π F k ≫ biproduct.ι F k = 𝟙 (⨁ F) := biproduct.total
  have happ : (∑ k : ι, ((biproduct.π F k ≫ biproduct.ι F k).hom.app i).hom) v = v := by
    have h1 := congrArg (fun t : (⨁ F) ⟶ (⨁ F) => (t.hom.app i).hom v) hsum
    have h2 : ((∑ k : ι, biproduct.π F k ≫ biproduct.ι F k).hom.app i).hom =
        ∑ k : ι, ((biproduct.π F k ≫ biproduct.ι F k).hom.app i).hom := by
      have : (∑ k : ι, biproduct.π F k ≫ biproduct.ι F k).hom =
          ∑ k : ι, (biproduct.π F k ≫ biproduct.ι F k).hom :=
        map_sum (StabFD.ι.mapAddHom (X := ⨁ F) (Y := ⨁ F)) _ _
      rw [this]
      ext w
      have h3 : ((∑ k : ι, (biproduct.π F k ≫ biproduct.ι F k).hom).app i).hom =
          ∑ k : ι, (((biproduct.π F k ≫ biproduct.ι F k).hom).app i).hom := by
        let evi := (evaluation ℤ (ModuleCat.{0} ℚ)).obj i
        have h_app : (∑ k : ι, (biproduct.π F k ≫ biproduct.ι F k).hom).app i =
            ∑ k : ι, ((biproduct.π F k ≫ biproduct.ι F k).hom).app i :=
          map_sum (evi.mapAddHom (X := (⨁ F).obj) (Y := (⨁ F).obj)) _ _
        rw [h_app]
        exact map_sum ModuleCat.homAddEquiv _ _
      rw [h3]
    rw [h2] at h1
    exact h1
  rw [← happ, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  change ((biproduct.ι F k).hom.app i).hom (((biproduct.π F k).hom.app i).hom v) = 0
  rw [hpi k, map_zero]

/-- Explicit projective cover of `X : C` by a finite biproduct of `PInf` and `P m`, also showing
that `X` has injective transition maps whenever `X` is projective. -/
theorem exists_proj_cover (X : C) :
    ∃ (P_cov : C) (_ : Projective P_cov) (p : P_cov ⟶ X) (_ : Epi p),
      ∀ {i j : ℤ} (h : i ≤ j), Function.Injective (P_cov.obj.map (homOfLE h)).hom := by
  rcases X.property with ⟨hXfin, ⟨aX, haX⟩, ⟨bX, hbX⟩⟩
  let a : ℤ := min aX bX
  let b : ℤ := max aX bX
  have hab : a ≤ b := min_le_max
  have ha' : ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (X.obj.map (homOfLE h)) :=
    fun m n h hn => haX m n h (le_trans hn (min_le_left _ _))
  have hb' : ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (X.obj.map (homOfLE h)) :=
    fun m n h hm => hbX m n h (le_trans (le_max_right _ _) hm)
  let ι := Fin (Module.finrank ℚ (X.obj.obj a)) ⊕
    (Σ m : Finset.Icc a b, Fin (Module.finrank ℚ (X.obj.obj m.1)))
  let F : ι → C := fun idx =>
    match idx with
    | Sum.inl _ => PInf
    | Sum.inr ⟨m, _⟩ => P m.1
  haveI : ∀ idx : ι, Projective (F idx) := fun idx =>
    match idx with
    | Sum.inl _ => PInf_projective
    | Sum.inr ⟨m, _⟩ => P_projective m.1
  haveI : ∀ n : ℤ, Module.Finite ℚ (X.obj.obj n) := hXfin
  let f : ∀ idx : ι, F idx ⟶ X := fun idx =>
    match idx with
    | Sum.inl j => homFromPInf X a ha' ((Module.finBasis ℚ (X.obj.obj a)) j)
    | Sum.inr ⟨m, j⟩ => homFromP m.1 X ((Module.finBasis ℚ (X.obj.obj m.1)) j)
  let p : ⨁ F ⟶ X := biproduct.desc f
  have hsurj : ∀ n : ℤ, Function.Surjective (p.hom.app n).hom := fun n => by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    by_cases hna : n ≤ a
    · haveI := ha' n a hna (le_refl a)
      intro v _
      let w : X.obj.obj a := (X.obj.map (homOfLE hna)).hom v
      have hw : w ∈ Submodule.span ℚ (Set.range (Module.finBasis ℚ (X.obj.obj a))) := by
        rw [(Module.finBasis ℚ (X.obj.obj a)).span_eq]; trivial
      have hv : v = (inv (X.obj.map (homOfLE hna))).hom w := by
        have := congrArg (fun t : X.obj.obj n ⟶ X.obj.obj n => t.hom v)
          (IsIso.hom_inv_id (X.obj.map (homOfLE hna)))
        simpa [w] using this.symm
      rw [hv]
      have hspan : Submodule.span ℚ (Set.range (Module.finBasis ℚ (X.obj.obj a))) ≤
          (LinearMap.range (p.hom.app n).hom).comap (inv (X.obj.map (homOfLE hna))).hom := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change (inv (X.obj.map (homOfLE hna))).hom ((Module.finBasis ℚ (X.obj.obj a)) j) ∈
          LinearMap.range (p.hom.app n).hom
        refine ⟨((biproduct.ι F (Sum.inl j)).hom.app n).hom (show PInf.obj.obj n from (1 : ℚ)), ?_⟩
        have hcomp : biproduct.ι F (Sum.inl j) ≫ p = f (Sum.inl j) := biproduct.ι_desc f (Sum.inl j)
        have h1 := congrArg (fun t : PInf ⟶ X => (t.hom.app n).hom (show PInf.obj.obj n from (1 : ℚ))) hcomp
        dsimp [f, homFromPInf] at h1
        simp only [dif_pos hna] at h1
        change (p.hom.app n).hom (((biproduct.ι F (Sum.inl j)).hom.app n).hom (show PInf.obj.obj n from (1 : ℚ))) =
          (1 : ℚ) • ((inv (X.obj.map (homOfLE hna))).hom ((Module.finBasis ℚ (X.obj.obj a)) j)) at h1
        rw [one_smul] at h1
        exact h1
      exact hspan hw
    · by_cases hnb : n ≤ b
      · have hn_mem : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hnb⟩
        rw [← (Module.finBasis ℚ (X.obj.obj n)).span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        let one_n : (P n).obj.obj n := (ofQ (le_refl n)).hom (1 : ℚ)
        refine ⟨((biproduct.ι F (Sum.inr ⟨⟨n, hn_mem⟩, j⟩)).hom.app n).hom one_n, ?_⟩
        have hcomp : biproduct.ι F (Sum.inr ⟨⟨n, hn_mem⟩, j⟩) ≫ p = f (Sum.inr ⟨⟨n, hn_mem⟩, j⟩) :=
          biproduct.ι_desc f (Sum.inr ⟨⟨n, hn_mem⟩, j⟩)
        have h1 := congrArg (fun t : P n ⟶ X => (t.hom.app n).hom one_n) hcomp
        dsimp [f, homFromP, one_n] at h1
        simp only [dif_pos (le_refl n)] at h1
        change (p.hom.app n).hom (((biproduct.ι F (Sum.inr ⟨⟨n, hn_mem⟩, j⟩)).hom.app n).hom one_n) =
          ((toQ (le_refl n)).hom ((ofQ (le_refl n)).hom (1 : ℚ))) •
            ((X.obj.map (homOfLE (le_refl n))).hom ((Module.finBasis ℚ (X.obj.obj n)) j)) at h1
        have heq : (toQ (le_refl n)).hom ((ofQ (le_refl n)).hom (1 : ℚ)) = (1 : ℚ) := by
          have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ))
            (show ofQ (le_refl n) ≫ toQ (le_refl n) = 𝟙 _ by simp [ofQ, toQ])
          simpa using this
        have hid : (X.obj.map (homOfLE (le_refl n))).hom ((Module.finBasis ℚ (X.obj.obj n)) j) =
            (Module.finBasis ℚ (X.obj.obj n)) j := by
          have : homOfLE (le_refl n) = 𝟙 n := rfl
          rw [this, X.obj.map_id]; rfl
        rw [heq, one_smul, hid] at h1
        exact h1
      · have hbn : b ≤ n := by omega
        have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_refl b⟩
        have := hb' b n hbn (le_refl b)
        intro v _
        let w : X.obj.obj b := (inv (X.obj.map (homOfLE hbn))).hom v
        have hw : w ∈ Submodule.span ℚ (Set.range (Module.finBasis ℚ (X.obj.obj b))) := by
          rw [(Module.finBasis ℚ (X.obj.obj b)).span_eq]; trivial
        have hv : v = (X.obj.map (homOfLE hbn)).hom w := by
          have := congrArg (fun t : X.obj.obj n ⟶ X.obj.obj n => t.hom v)
            (IsIso.inv_hom_id (X.obj.map (homOfLE hbn)))
          simpa [w] using this.symm
        rw [hv]
        have hspan : Submodule.span ℚ (Set.range (Module.finBasis ℚ (X.obj.obj b))) ≤
            (LinearMap.range (p.hom.app n).hom).comap (X.obj.map (homOfLE hbn)).hom := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          change (X.obj.map (homOfLE hbn)).hom ((Module.finBasis ℚ (X.obj.obj b)) j) ∈
            LinearMap.range (p.hom.app n).hom
          let one_n : (P b).obj.obj n := (ofQ hbn).hom (1 : ℚ)
          refine ⟨((biproduct.ι F (Sum.inr ⟨⟨b, hb_mem⟩, j⟩)).hom.app n).hom one_n, ?_⟩
          have hcomp : biproduct.ι F (Sum.inr ⟨⟨b, hb_mem⟩, j⟩) ≫ p = f (Sum.inr ⟨⟨b, hb_mem⟩, j⟩) :=
            biproduct.ι_desc f (Sum.inr ⟨⟨b, hb_mem⟩, j⟩)
          have h1 := congrArg (fun t : P b ⟶ X => (t.hom.app n).hom one_n) hcomp
          dsimp [f, homFromP, one_n] at h1
          simp only [dif_pos hbn] at h1
          change (p.hom.app n).hom (((biproduct.ι F (Sum.inr ⟨⟨b, hb_mem⟩, j⟩)).hom.app n).hom one_n) =
            ((toQ hbn).hom ((ofQ hbn).hom (1 : ℚ))) •
              ((X.obj.map (homOfLE hbn)).hom ((Module.finBasis ℚ (X.obj.obj b)) j)) at h1
          have heq : (toQ hbn).hom ((ofQ hbn).hom (1 : ℚ)) = (1 : ℚ) := by
            have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ))
              (show ofQ hbn ≫ toQ hbn = 𝟙 _ by simp [ofQ, toQ])
            simpa using this
          rw [heq, one_smul] at h1
          exact h1
        exact hspan hw
  haveI : Epi p := epi_of_app_surjective p hsurj
  have hinj : ∀ {i j : ℤ} (h : i ≤ j), Function.Injective ((⨁ F).obj.map (homOfLE h)).hom :=
    biproduct_map_injective F fun idx =>
      match idx with
      | Sum.inl _ => fun h => PInf_map_injective h
      | Sum.inr ⟨m, _⟩ => fun h => P_map_injective m.1 h
  exact ⟨⨁ F, projective_biproduct F, p, inferInstance, hinj⟩

instance : EnoughProjectives C where
  presentation X := by
    obtain ⟨P_cov, hP, p, hp, _⟩ := exists_proj_cover X
    exact ⟨{ p := P_cov, projective := hP, f := p, epi := hp }⟩

instance : EnoughInjectives C where
  presentation X := by
    rcases X.property with ⟨hXfin, ⟨aX, haX⟩, ⟨bX, hbX⟩⟩
    let a : ℤ := min aX bX
    let b : ℤ := max aX bX
    have hab : a ≤ b := min_le_max
    have ha' : ∀ (m n : ℤ) (h : m ≤ n), n ≤ a → IsIso (X.obj.map (homOfLE h)) :=
      fun m n h hn => haX m n h (le_trans hn (min_le_left _ _))
    have hb' : ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (X.obj.map (homOfLE h)) :=
      fun m n h hm => hbX m n h (le_trans (le_max_right _ _) hm)
    let ι := Fin (Module.finrank ℚ (X.obj.obj b)) ⊕
      (Σ m : Finset.Icc a b, Fin (Module.finrank ℚ (X.obj.obj m.1)))
    let F : ι → C := fun idx =>
      match idx with
      | Sum.inl _ => PInf
      | Sum.inr ⟨m, _⟩ => I m.1
    haveI : ∀ idx : ι, Injective (F idx) := fun idx =>
      match idx with
      | Sum.inl _ => PInf_injective
      | Sum.inr ⟨m, _⟩ => I_injective m.1
    haveI : ∀ n : ℤ, Module.Finite ℚ (X.obj.obj n) := hXfin
    let f : ∀ idx : ι, X ⟶ F idx := fun idx =>
      match idx with
      | Sum.inl j => homToPInf X b hb' ((Module.finBasis ℚ (X.obj.obj b)).coord j)
      | Sum.inr ⟨m, j⟩ => homToI m.1 X ((Module.finBasis ℚ (X.obj.obj m.1)).coord j)
    let q : X ⟶ ⨁ F := biproduct.lift f
    have hinj : ∀ n : ℤ, Function.Injective (q.hom.app n).hom := fun n => by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_cases hna : n ≤ a
      · have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_refl a, hab⟩
        haveI := ha' n a hna (le_refl a)
        have hzero : (X.obj.map (homOfLE hna)).hom v = 0 := by
          apply (Module.finBasis ℚ (X.obj.obj a)).ext_elem
          intro j
          have hcomp : q ≫ biproduct.π F (Sum.inr ⟨⟨a, ha_mem⟩, j⟩) = f (Sum.inr ⟨⟨a, ha_mem⟩, j⟩) :=
            biproduct.lift_π f (Sum.inr ⟨⟨a, ha_mem⟩, j⟩)
          have h1 := congrArg (fun t : X ⟶ I a => (t.hom.app n).hom v) hcomp
          have h1' : (f (Sum.inr ⟨⟨a, ha_mem⟩, j⟩) |>.hom.app n).hom v = 0 := by
            rw [← h1]; change ((biproduct.π F (Sum.inr ⟨⟨a, ha_mem⟩, j⟩)).hom.app n).hom ((q.hom.app n).hom v) = 0
            rw [hv, map_zero]
          dsimp [f, homToI] at h1'
          simp only [dif_pos hna] at h1'
          have h2 := congrArg (toQ hna).hom h1'
          change (toQ hna).hom ((ofQ hna).hom
              ((Module.finBasis ℚ (X.obj.obj a)).coord j ((X.obj.map (homOfLE hna)).hom v))) =
              (toQ hna).hom 0 at h2
          have hcancel : (toQ hna).hom ((ofQ hna).hom
              ((Module.finBasis ℚ (X.obj.obj a)).coord j ((X.obj.map (homOfLE hna)).hom v))) =
              (Module.finBasis ℚ (X.obj.obj a)).coord j ((X.obj.map (homOfLE hna)).hom v) := by
            have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ =>
              t.hom ((Module.finBasis ℚ (X.obj.obj a)).coord j ((X.obj.map (homOfLE hna)).hom v)))
              (show ofQ hna ≫ toQ hna = 𝟙 _ by simp [ofQ, toQ])
            simpa using this
          rw [hcancel, LinearMap.map_zero] at h2
          simpa using h2
        have hinj_a : Function.Injective (X.obj.map (homOfLE hna)).hom :=
          (ModuleCat.mono_iff_injective (X.obj.map (homOfLE hna))).mp inferInstance
        exact hinj_a (by rw [hzero, map_zero])
      · by_cases hnb : n ≤ b
        · have hn_mem : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hnb⟩
          apply (Module.finBasis ℚ (X.obj.obj n)).ext_elem
          intro j
          have hcomp : q ≫ biproduct.π F (Sum.inr ⟨⟨n, hn_mem⟩, j⟩) = f (Sum.inr ⟨⟨n, hn_mem⟩, j⟩) :=
            biproduct.lift_π f (Sum.inr ⟨⟨n, hn_mem⟩, j⟩)
          have h1 := congrArg (fun t : X ⟶ I n => (t.hom.app n).hom v) hcomp
          have h1' : (f (Sum.inr ⟨⟨n, hn_mem⟩, j⟩) |>.hom.app n).hom v = 0 := by
            rw [← h1]; change ((biproduct.π F (Sum.inr ⟨⟨n, hn_mem⟩, j⟩)).hom.app n).hom ((q.hom.app n).hom v) = 0
            rw [hv, map_zero]
          dsimp [f, homToI] at h1'
          simp only [dif_pos (le_refl n)] at h1'
          have h2 := congrArg (toQ (le_refl n)).hom h1'
          change (toQ (le_refl n)).hom ((ofQ (le_refl n)).hom
              ((Module.finBasis ℚ (X.obj.obj n)).coord j ((X.obj.map (homOfLE (le_refl n))).hom v))) =
              (toQ (le_refl n)).hom 0 at h2
          have hcancel : (toQ (le_refl n)).hom ((ofQ (le_refl n)).hom
              ((Module.finBasis ℚ (X.obj.obj n)).coord j ((X.obj.map (homOfLE (le_refl n))).hom v))) =
              (Module.finBasis ℚ (X.obj.obj n)).coord j v := by
            have hid : (X.obj.map (homOfLE (le_refl n))).hom v = v := by
              have : homOfLE (le_refl n) = 𝟙 n := rfl
              rw [this, X.obj.map_id]; rfl
            rw [hid]
            have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ =>
              t.hom ((Module.finBasis ℚ (X.obj.obj n)).coord j v))
              (show ofQ (le_refl n) ≫ toQ (le_refl n) = 𝟙 _ by simp [ofQ, toQ])
            simpa using this
          rw [hcancel, LinearMap.map_zero] at h2
          simpa using h2
        · have hbn : b ≤ n := by omega
          have := hb' b n hbn (le_refl b)
          have hzero : (inv (X.obj.map (homOfLE hbn))).hom v = 0 := by
            apply (Module.finBasis ℚ (X.obj.obj b)).ext_elem
            intro j
            have hcomp : q ≫ biproduct.π F (Sum.inl j) = f (Sum.inl j) :=
              biproduct.lift_π f (Sum.inl j)
            have h1 := congrArg (fun t : X ⟶ PInf => (t.hom.app n).hom v) hcomp
            have h1' : (f (Sum.inl j) |>.hom.app n).hom v = 0 := by
              rw [← h1]; change ((biproduct.π F (Sum.inl j)).hom.app n).hom ((q.hom.app n).hom v) = 0
              rw [hv, map_zero]
            dsimp [f, homToPInf] at h1'
            simp only [dif_neg (show ¬ n ≤ b by omega)] at h1'
            change (Module.finBasis ℚ (X.obj.obj b)).coord j ((inv (X.obj.map (homOfLE hbn))).hom v) = 0 at h1'
            simpa using h1'
          have hinj_b : Function.Injective (inv (X.obj.map (homOfLE hbn))).hom :=
            (ModuleCat.mono_iff_injective (inv (X.obj.map (homOfLE hbn)))).mp inferInstance
          exact hinj_b (by rw [hzero, map_zero])
    exact ⟨{ J := ⨁ F, injective := injective_biproduct F, f := q, mono := mono_of_app_injective q hinj }⟩

/-! ## The categorical obstruction: `proj C ≄ inj C` -/

/-- Every projective `X : C` has pointwise injective transition maps. -/
theorem projective_map_injective (X : C) [Projective X] {i j : ℤ} (h : i ≤ j) :
    Function.Injective (X.obj.map (homOfLE h)).hom := by
  obtain ⟨P_cov, _, p, _, hinjP⟩ := exists_proj_cover X
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 X) p
  intro x y hxy
  have hsi : Function.Injective (s.hom.app i).hom := by
    intro u v huv
    have hu : (p.hom.app i).hom ((s.hom.app i).hom u) = u := by
      have := congrArg (fun t : X ⟶ X => (t.hom.app i).hom u) hs
      exact this
    have hv : (p.hom.app i).hom ((s.hom.app i).hom v) = v := by
      have := congrArg (fun t : X ⟶ X => (t.hom.app i).hom v) hs
      exact this
    rw [← hu, ← hv, huv]
  apply hsi
  apply hinjP h
  have h1 := congrArg (fun t : X.obj.obj i ⟶ P_cov.obj.obj j => t.hom x) (s.hom.naturality (homOfLE h))
  have h2 := congrArg (fun t : X.obj.obj i ⟶ P_cov.obj.obj j => t.hom y) (s.hom.naturality (homOfLE h))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2, hxy]

/-- Every nonzero projective `X : C` admits a nonzero morphism to `PInf`. -/
theorem not_subsingleton_hom_PInf (X : C) [Projective X] (hX : ¬ Subsingleton (X ⟶ X)) :
    ¬ Subsingleton (X ⟶ PInf) := by
  have hne : ∃ n₀ : ℤ, ∃ v : X.obj.obj n₀, v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hX
    refine ⟨fun f g => ?_⟩
    apply ObjectProperty.hom_ext
    ext n v
    rw [hall n v, map_zero, map_zero]
  obtain ⟨n₀, v₀, hv₀⟩ := hne
  rcases X.property.2.2 with ⟨b₀, hb₀⟩
  let b := max b₀ n₀
  have hb : ∀ (m n : ℤ) (h : m ≤ n), b ≤ m → IsIso (X.obj.map (homOfLE h)) :=
    fun m n h hm => hb₀ m n h (le_trans (le_max_left _ _) hm)
  have hn₀b : n₀ ≤ b := le_max_right _ _
  let vb : X.obj.obj b := (X.obj.map (homOfLE hn₀b)).hom v₀
  have hvb : vb ≠ 0 := by
    intro h0
    apply hv₀
    exact projective_map_injective X hn₀b (by rw [map_zero]; exact h0)
  -- Since vb ≠ 0 in a ℚ-vector space, there exists a linear functional φ with φ vb = 1
  let g : ℚ →ₗ[ℚ] X.obj.obj b := LinearMap.toSpanSingleton ℚ (X.obj.obj b) vb
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have : c • vb = 0 := by simpa [g] using hc
    rcases smul_eq_zero.mp this with rfl | h0
    · rfl
    · exact absurd h0 hvb
  obtain ⟨φ, hφ⟩ := linearMap_extend g hg LinearMap.id
  have hφvb : φ vb = 1 := by
    have := congrArg (fun t : ℚ →ₗ[ℚ] ℚ => t 1) hφ
    simpa [g] using this
  let f : X ⟶ PInf := homToPInf X b hb φ
  intro hsub
  have hf0 : f = 0 := Subsingleton.elim f 0
  have h1 : (f.hom.app b).hom vb = 0 := by rw [hf0]; rfl
  have h2 : (f.hom.app b).hom vb = (1 : ℚ) := by
    dsimp [f, homToPInf]
    rw [dif_pos (le_refl b)]
    have hid : (X.obj.map (homOfLE (le_refl b))).hom vb = vb := by
      have : homOfLE (le_refl b) = 𝟙 b := rfl
      rw [this, X.obj.map_id]; rfl
    change φ ((X.obj.map (homOfLE (le_refl b))).hom vb) = 1
    rw [hid, hφvb]
  have h3 : (1 : ℚ) = 0 := h2.symm.trans h1
  exact one_ne_zero h3

/-- For every `J : C`, there exists `m : ℤ` such that `Subsingleton (I m ⟶ J)` while
`¬ Subsingleton (I m ⟶ I m)`. -/
theorem exists_inj_no_hom (J : C) :
    ∃ m : ℤ, ¬ Subsingleton (I m ⟶ I m) ∧ Subsingleton (I m ⟶ J) := by
  rcases J.property.2.1 with ⟨a, ha⟩
  refine ⟨a - 1, ?_, ?_⟩
  · intro hsub
    have h10 : (𝟙 (I (a - 1)) : I (a - 1) ⟶ I (a - 1)) = 0 := Subsingleton.elim _ _
    let one_m : (I (a - 1)).obj.obj (a - 1) := (ofQ (le_refl (a - 1))).hom (1 : ℚ)
    have h1 : ((𝟙 (I (a - 1)) : I (a - 1) ⟶ I (a - 1)).hom.app (a - 1)).hom one_m = 0 := by
      rw [h10]; rfl
    have h2 : (toQ (le_refl (a - 1))).hom one_m = (1 : ℚ) := by
      have := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ))
        (show ofQ (le_refl (a - 1)) ≫ toQ (le_refl (a - 1)) = 𝟙 _ by simp [ofQ, toQ])
      simpa [one_m] using this
    have h3 : (toQ (le_refl (a - 1))).hom one_m = 0 := by
      have := congrArg (toQ (le_refl (a - 1))).hom h1
      exact this.trans (LinearMap.map_zero _)
    rw [h2] at h3
    exact one_ne_zero h3
  · refine ⟨fun f g => ?_⟩
    suffices h0 : ∀ u : I (a - 1) ⟶ J, u = 0 by rw [h0 f, h0 g]
    intro u
    apply ObjectProperty.hom_ext
    ext n : 2
    apply ModuleCat.hom_ext; ext v
    by_cases hn : n ≤ a - 1
    · have hna : n ≤ a := by omega
      have := ha n a hna (le_refl a)
      have hinj : Function.Injective (J.obj.map (homOfLE hna)).hom :=
        (ModuleCat.mono_iff_injective (J.obj.map (homOfLE hna))).mp inferInstance
      apply hinj
      change (J.obj.map (homOfLE hna)).hom ((u.hom.app n).hom v) = (J.obj.map (homOfLE hna)).hom 0
      rw [map_zero]
      have hnat := congrArg (fun t : (I (a - 1)).obj.obj n ⟶ J.obj.obj a => t.hom v)
        (u.hom.naturality (homOfLE hna))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
      have hzero : ((I (a - 1)).obj.map (homOfLE hna)).hom v = 0 := by
        dsimp [I, IObj]
        rw [dif_neg (by omega)]
        rfl
      rw [← hnat, hzero, map_zero]
    · haveI : Subsingleton ((I (a - 1)).obj.obj n) := subsingleton_if_neg hn
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv; simp

end OMA_P_mo_508173

open OMA_P_mo_508173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508173.main) := by
  intro hmain
  obtain ⟨E⟩ := hmain ℚ C hom_finite
  let P0 : ObjectProperty.FullSubcategory (fun X : C => Projective X) := ⟨PInf, PInf_projective⟩
  let J : ObjectProperty.FullSubcategory (fun X : C => Injective X) := E.functor.obj P0
  obtain ⟨m, hY_ne, hYJ⟩ := exists_inj_no_hom J.obj
  let Y : ObjectProperty.FullSubcategory (fun X : C => Injective X) := ⟨I m, I_injective m⟩
  let X : ObjectProperty.FullSubcategory (fun X : C => Projective X) := E.inverse.obj Y
  have hX_ne : ¬ Subsingleton (X.obj ⟶ X.obj) := by
    intro hsub
    apply hY_ne
    refine ⟨fun f g => ?_⟩
    have hf : (ObjectProperty.homMk f : Y ⟶ Y) = ObjectProperty.homMk g := by
      apply E.inverse.map_injective
      apply ObjectProperty.hom_ext
      exact hsub.elim _ _
    exact congrArg (fun t : Y ⟶ Y => t.hom) hf
  have : Projective X.obj := X.property
  have hXP : ¬ Subsingleton (X.obj ⟶ PInf) := not_subsingleton_hom_PInf X.obj hX_ne
  apply hXP
  refine ⟨fun f g => ?_⟩
  have heq : (ObjectProperty.homMk f : X ⟶ P0) = ObjectProperty.homMk g := by
    apply E.functor.map_injective
    have h1 : E.functor.obj X ≅ Y := E.counitIso.app Y
    have hsub2 : Subsingleton (E.functor.obj X ⟶ J) :=
      ⟨fun u v => by
        have hku : h1.inv ≫ u = h1.inv ≫ v := by
          apply ObjectProperty.hom_ext
          exact hYJ.elim (h1.inv ≫ u).hom (h1.inv ≫ v).hom
        exact (cancel_epi h1.inv).mp hku⟩
    exact hsub2.elim _ _
  exact congrArg (fun t : X ⟶ P0 => t.hom) heq

